import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x10601c02803,0x2041081101201401802003,0x2a03402803,0x8a03402803,0x4a05402803,0x8a05402803,0x8a09402803,0x4e05c03803,0x8e05c03803,0x8e09c03803,0x20c2182302602c03804007,0x9204404807,0x5206408809,0x9206408809,0x12222408809,0x3a04406805,0x5a04406805,0x9a04406805,0x5a0740880d,0x9a0740880d,0x9a0b40880d,0x1222340880d,0x5e04407807,0x9e04407807,0x5e07c0880f,0x9e0bc0880f,0x12223c0880f,0x1220440780d,0x1220840880f,0x1220c40880f,0x1220c40880d,0x1220c408809,0x12214408809,0x1220c410811,0x12214410811,0x12214418811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0x3a0640a805,0x6a0740c815,0x6a0640a805,0x12a0d40c815,0x4504a03403805409004,0x8a903,0x3e0640b807,0x6e07c0c817,0xae07c0c817,0x6e0640b807,0xae0640b807,0xae0dc0c817,0x12e0dc0c817,0x12e15c0c817,0x22c2582b03603c05c09006,0x8b903,0x720640b815,0x4602c0380400640a008,0x4602c0380400640b008,0x4602c0380320580a008,0x4602c0380400640b014,0x4602c0200320580a008,0x4601c0200320580a008,0x2301601c0200320580a008,0xf21641c819,0x8c907,0x8c911,0x13607c0e81b,0x1360ec0e81b,0x13616c0e81b,0x13616c1d81b,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x17626c1d81b,0x1b626c2d81b,0x8d903,0x8d915,0x8d917,0x3a06c0a80d,0x7a0740d815,0xba0740d815,0xba0f40e81b,0x2382702e03c0400740a00c,0x3e06c0b80f,0x7e07c0d817,0xbe07c0d817,0xbe0fc0f81b,0x23c2782f03e04007c0b00e,0x8f919,0x420740c811,0x820840e811,0x820840c811,0xc20840c811,0xc210410811,0x6a0b414825,0x5a0a412805,0x14a0b414825,0x14a0d414825,0xca0d416825,0x14a0d416825,0x2482903203405009411004,0x2482903202c05009411004,0x2481901a02c05009411004,0x92903,0x6e0bc14827,0x14e0bc14827,0x6e0a413807,0x14e0dc14827,0x14e19c14827,0x6e0bc13807,0x14e0dc17827,0x24c2983303605c09c11006,0x24c2983302e05009c11006,0x93903,0x1520c414825,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a01c03005209812008,0x2501a01c03005209812008,0x94911,0x94919,0x760bc1682b,0x1560bc1682b,0x1560ec1682b,0x1561ac1682b,0x1561ac1782b,0xda0f41682b,0x2582b03603c0600b41200c,0x2582b03603c05a0a81200c,0x2582b03603c0600b41500c,0x2582b03603c0600b415024,0xfa1b41e82d,0x96911,0x96919,0x96929,0x7e0c417827,0x7e0bc1580f,0x7e0bc1380f,0x25c2b83703e05e0a81300e,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0xfe1bc1f82f,0x97919,0x620bc16811,0x620bc14811,0x820c417811,0xe20c417811,0x620b414811,0x820c416811,0xe20c416811,0x820c414811,0xe20c414811,0xe210418811,0x760dc1a833,0xe60dc1a833,0x2642c83903a0680cc11012,0x2641c81d0360680cc11012,0x7a0d419815,0xea0d419815,0x7a0d412815,0xea0f41a825,0xea0f41a815,0x16a0f41a815,0x16a1d41e835,0xea0d412815,0x16a0d412815,0x16a1d41a825,0x16a1d41a815,0x2682d03a03c0700d419024,0xf21d41c835,0x7e0dc19817,0x7e0dc13817,0xee0fc1b817,0x16e0fc1b817,0x16e1dc1f837,0xee0dc13817,0x16e1dc1b827,0x16e1dc1b817,0x26c2d83b03e0700dc13016,0x26c2d83b03e0700dc19016,0x9b919,0x720dc14819,0xf20e41b819,0x820e41a819,0xf21041c835,0xf20e41a829,0xf20e41a819,0xf21041c829,0xf21041c819,0x1721e420839,0xf20e414819,0x1721e41c819,0x1021e420839,0x7e0f41d81b,0x7a0ec1581b,0xf60f41d81b,0x7e0ec1581b,0xf60fc1d81b,0xf60ec1581b,0x820f41d835,0xfa1041e83b,0x7a0ec1a82d,0xfa0f41d835,0x820f41a82d,0x820f41a81d,0xfa1041e835,0x17a1041e835,0x820f41681d,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0x17a1f41e835,0xfa0f41681d,0x17a0f41681d,0x1822f42083d,0x820fc1b82f,0xfe1041f837,0x17e1041f837,0xfe1041f82f,0xfe1041f81f,0x17e1fc2083f,0x7e0ec1b82f,0xfe0fc1d837,0xfe0fc1d82f,0xfe0fc1b82f,0x17e1fc1f837,0xfe0fc1781f,0x27c2f83f03f0740d81701e,0x27c2f82003f0740d81701e,0x1822fc2083f,0x9f903,0x9f91b,0x1821041f83d,0x280300400410780e018020,0x2803004004107c0e018020,0x2803004004107c0f018020,0x2803004004107c0f01c020,0x2803004004107c0f01c030,0x2803002083e0780e018020,0x2802002083e0780e018020,0xa0911,0xa0919,0xa091d,0xa0929,0xa092d,0xca13424845,0x9a12422805,0x5106206409811421004,0xa2903,0xa2915,0xae13c24847,0xce13c24847,0x9e12423807,0xce15c24847,0xae12423807,0xce12423807,0xae13c23807,0x28c3183305609c11c21006,0xa3903,0xa3917,0xd212423845,0x1921a424847,0x290320340580a012422008,0x290320340580a012423008,0x2903202c05009211822008,0x2901a02c05009211822008,0xa4911,0xa4919,0xa4929,0xa4941,0xd613c2684b,0x2943283505a09c12c2100a,0x2943283505a09812c2100a,0xa591b,0xba13425845,0xda13425845,0x9a12c2280d,0xda17426845,0xba1342280d,0xda1342280d,0x19a1b426845,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0x2983302e05009a1282200c,0x2983303605c0a013425044,0x2981b02e05009a1282200c,0xa6919,0xa6941,0xbe13c25847,0xde13c25847,0xde17c2784b,0xde17c27847,0xbe13c2380f,0x19e17c27847,0x19e1bc27847,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c3382f05009e1282300e,0x29c1b82f05009e1282300e,0xfe1bc2f84f,0xa7911,0xa7919,0xa7949,0xa213c26811,0xa213c24811,0xc214427811,0xa213424811,0xc214426811,0xe214426811,0xc214424811,0xe214424811,0xe218428811,0x548690720b414c21012,0x548690720ac14c21012,0x5486905a0ac14c21012,0xa9903,0xa991b,0xae14c23817,0xbe15c23817,0xee17c2b817,0xee15c23817,0x1ae1dc2b817,0x2ac3583b05e0b015c23016,0x2ac3583b05e0b015c29016,0x2ac3583b05e0b015c29046,0x2ac1d82f0580ae14823016,0xab919,0xab949,0xab94f,0xf21842c857,0xc21642b819,0xf21642b849,0xb215c24819,0xf21642b819,0xf21842c819,0x1b21e430859,0x1b21842c819,0xf216424819,0x1b21e42c819,0xbe1742d81b,0xba16c2981b,0xf616c2981b,0x2b43683d05e0b816c2904a,0xfa1842e85b,0xfa1842e84d,0xc21742681d,0x1ba1842e84d,0xfa1842e81d,0x1ba1f43085d,0x5706e07c0ba1682601c,0xae903,0xc217c2d84f,0xfe1842f85b,0xc217c2b84f,0xfe1842f857,0x1be1842f857,0xfe1842f84f,0xc217c2781f,0x1be1842f84f,0xfe1842f81f,0x1be1fc3085f,0xfe17c2b84f,0x1be17c2b84f,0x1be1fc2f857,0x2c0380400610b816028020,0x2c0380400610bc16028020,0x2c0380400610bc17028020,0x2c0380400610bc1702c020,0x2c03803085e0b816028020,0x2c0380400610bc1702c050,0x2c02003085e0b816028020,0xb0907,0xb0911,0xb0919,0xb091d,0xb091f,0xb0929,0xb092d,0xb092f,0xb0935,0xb0941,0xb0949,0xb094d,0xb094f,0xb0957,0xb095b,0x1c619c32863,0x1c61ac33863,0x1c61cc33863,0x1c61cc35863,0x2c41c8350660c818c21022,0xb1903,0xb1915,0xb1917,0xb191b,0xb1925,0xb1927,0xb1933,0xb193f,0xb1945,0xb1947,0xb194b,0xb1953,0xea1a432863,0xda19431845,0xea19431845,0xca18c22825,0xde19c31847,0xee19c31847,0xf21a433849,0xf21a433829,0xf21a432849,0xf21a432829,0xf21c434849,0xf21c434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0x3a438869,0xf61b435863,0xde1ac3184b,0xf61ac3184b,0xd618c2582b,0x2d43a83d06e0d81ac2502a,0xe21b43584d,0xfa1b43584d,0xfa1b43582d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0xfa1b43282d,0xfa1b42682d,0x1da1f43684d,0x2d83b03806d0d41902602c,0x3b43886d,0xb6963,0xfe1c43786b,0xfe1c43784f,0xfe1c43782f,0xe21bc2782f,0xfe1bc3584f,0xfe1bc3582f,0xfe1bc3384f,0xfe1bc3382f,0xfe1bc2782f,0x1de1fc3784f,0x1de1fc3782f,0x1de1bc2782f,0x2dc3b83806f0d41982702e,0x3bc3886f,0xb7933,0x2e02003886e0d81a028030,0xb8911,0xb8919,0xb8929,0xb8941,0xb8949,0xb8961,0xee1d439863,0xf61d439863,0xea1cc31853,0xea1cc31833,0xf61dc39863,0xf61cc31853,0xe618c29833,0x2e43c83d0760e81cc29032,0xf21dc3a873,0xfa1e43a873,0xf21d439835,0xfa1e43a865,0xfa1e43a835,0x1ea1f43c875,0xf21d432835,0x1ea1e43a835,0x5d07a07c0ea1c832034,0x1021f43c875,0xba903,0xba927,0xba963,0xfe1e43b873,0xf21dc39857,0xf21dc39837,0xfe1e43b867,0xfe1e43b857,0xfe1e43b837,0x1ee1fc3c877,0xf21dc33857,0xf21dc33837,0xf21dc2b837,0x1ee1e43b857,0x1ee1e43b837,0xfe1dc2b837,0x2ec3d83f0770e41982b036,0xbb903,0xbb91b,0xbb93f,0xbb963,0xbb975,0xf21dc3a869,0xf21dc3a859,0xf21dc3a839,0xf21dc34839,0xf21d434839,0x5e0400790e81a02c038,0x5e0400790ec1a02c038,0x5e03c8760e81a02c038,0x5e0400790ec1d02c038,0x5e0400790ec1d034038,0x5e0400790ec1d034058,0x2f02003c8760e81a02c038,0xbc911,0xbc919,0xbc91f,0xbc929,0xbc92d,0xbc92f,0xbc935,0xbc937,0xbc941,0xbc949,0xbc94d,0xbc94f,0xbc957,0xbc961,0xbc96b,0xbc971,0xbc973,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61fc3e87b,0x1f61f43d86b,0x1f61f43d83b,0xfe1ec3585b,0x1f61fc3d86b,0x1f61fc3d83b,0xfa1ec3a86d,0xfa1ec3a85d,0xfa1ec3a83d,0xfa1ec3683d,0xfa1d43685d,0xfa1d43683d,0xfa1d42e83d,0x1fa1f43a85d,0x2f83f04007d0e81b02e03c,0x2f83f04007d0f41b02e03c,0x2f83f04007d0f41d02e03c,0x2f83f04007d0f41d03603c,0x2f83f04007d0f41d03605c,0xbe941,0xbe961,0xbe979,0xfe1ec3b86f,0xfe1ec3b85f,0xfe1ec3b83f,0xfe1ec3783f,0xfe1ec2f83f,0xfe1dc3783f,0xfe1dc2f83f,0x1fe1fc3b83f,0x2fc3f83f87a0ec1b82f03e,0x2fc3f84007f0ec1b82f03e,0x2fc3f84007f0f41b82f03e,0x2fc3f84007f0f41d82f03e,0x2fc3f84007f0f41d83703e,0x2fc3f84007f0f41d83705e,0xbf919,0xbf929,0xbf941,0xbf94f,0xbf961,0xbf971,0xbf979,0x1021fc3e879,0x1021fc3c871,0x1021fc3c861,0x1021fc3c841,0x1021fc30841,0x1021f43c861,0x1021f43c841,0x1021e438861,0x1021e438841,0x1021e430841,0x2022043c861,0x21441803,0x21c41803,0x12a23442883,0x1922a448889,0x15a2744888d,0x19a2744888d,0x19a2b44888d,0x3305609c11a2284200c,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x12223c46811,0x12223c44811,0x14224447811,0x1a224447811,0x12223444811,0x14224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x16228448811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x1aa2d44e895,0x1aa2d44a815,0x5a09c12a24842014,0x1ea3545a895,0x1ae2dc4f897,0x1ae2dc4b817,0x6b09e12e24843016,0x5b09e12e24843016,0x1ee35c5b897,0x13e2744d81b,0x1762744d81b,0x1b62744d81b,0x17627c4d81b,0x1b627c4d81b,0x1b62ec4d81b,0x3685d09e13826c4908a,0x1422744d895,0x1ba2844e89b,0x13a26c4a88d,0x17a2744d895,0x1ba2744d895,0x1ba2744d88d,0x1ba2f44e89b,0x3705e0a013a2504601c,0x14227c4d897,0x17e27c4d897,0x1be27c4d897,0x1be27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x1822844f891,0x1c22844f891,0x1822844e891,0x1c22844e891,0x1c230450891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x3905a0a814a28842024,0x390560a814a28842024,0x1722d4548a5,0x16e2bc548a7,0x15e2a453827,0x16e2a453827,0x16e2bc53827,0x3985b0ae14e28843026,0x398570a814e28843026,0x1722dc548a7,0x15229c52889,0x1d22e4548a7,0x1722a444829,0x1d22e454829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a0580a914c29044028,0x3a05c0b015229852028,0x2e0580a914c29044028,0x1762bc568ab,0x15e2b45582b,0x1762b45582b,0x1762bc5582b,0x3a85d0ae1562884502a,0x3a85d0ac1562884502a,0x3a85d0ae1582ac5108a,0x1da2f4568ab,0x3b05e0b015a2904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x2f0580ad1542904602c,0x3b05e0b015a2a85208c,0x17e2bc558a7,0x1de2bc558a7,0x1de2fc578ab,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b85f0b015e2a85302e,0x2f8580af1542984702e,0x1822fc588af,0x2c457891,0x1622b454891,0x1822c456891,0x2c456891,0x1822c454891,0x2c454891,0x30458891,0x1762dc5a8b3,0x16e2d459833,0x1762dc59833,0x3c85d0b616628849032,0x3c85d0b416628849032,0x3c85d0b61682cc51092,0x1722dc5a8b3,0x1722d459895,0x17a2d4598a5,0x17a2d459895,0x1ea2f45a8b3,0x16a2cc52895,0x1ea2d4598a5,0x1ea2d459835,0x17a2e45a895,0x1722d452895,0x1722d44a835,0x1ea2e45a835,0x17a2d452895,0x1ea2f45a8a5,0x17a2d44a835,0x1ea2f45a835,0x1ea2d452835,0x3d05e0b816a2904a034,0x3d05e0b51642904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1822f45c8b5,0x1ee2fc5c8b7,0x1722dc53897,0x1ee2e45b8a7,0x1722dc53837,0x1722dc4b837,0x1ee2e45b837,0x17e2dc598a7,0x1ee2fc5b8b3,0x1ee2dc598a7,0x1ee2dc59837,0x17e2dc53897,0x1ee2fc5b8a7,0x17e2dc53837,0x17e2dc4b837,0x1ee2fc5b837,0x16e29c4b837,0x1ee2dc53837,0x3d85f0b71642984b036,0x3d85f0b816e2984b036,0x3d85c0b71642984b036,0x3d85f0b816e2c84b036,0x3d85f0b816e2c853036,0x2f85c0b71642984b036,0x1822fc5c8b7,0x1822e45b8b5,0x1722dc5a8a9,0x1822e45b8a9,0x1822e45b839,0x1722dc54839,0x1822e45a8a9,0xc01722d054038,0xb916c2d054038,0x17e2f45d89b,0x17a2ec5989b,0x17a2ec5589b,0x1f62f45d89b,0x17e2ec5989b,0x17e2ec5589b,0x1f62fc5d89b,0x1762cc5589b,0x1f62ec5589b,0x3e85f0bc1762c85503a,0x1822f45d8b5,0x1822f45d8ad,0x1fa3045e8bb,0x1822f45d83d,0x17a2ec5a8ad,0x1fa2f45d8b5,0x17a2ec5a83d,0x1fa2f45d8ad,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1822f45689d,0x1fa3045e8ad,0x1fa3045e89d,0x1fa3045e83d,0x1fa2f45a8ad,0x17a2d45683d,0x1fa2f45a83d,0x1fa2f45689d,0x3f0600bd1742b04e03c,0x1822fc5d8b7,0x1822fc5d8af,0x1fe3045f8bb,0x1822fc5b8af,0x1822fc5b89f,0x1fe3045f8b7,0x1822fc5b83f,0x1822fc5789f,0x1fe3045f8af,0x1fe3045f89f,0x1fe3045f83f,0x17e2ec5b8af,0x1fe2fc5d8b7,0x17e2ec5b83f,0x1fe2fc5d8af,0x1fe2fc5b8af,0x17e2dc5783f,0x17e2dc4f83f,0x1fe2fc5b83f,0x1fe2fc5789f,0x1fe2fc5783f,0x3f85f8ba16c2b84f03e,0x2023fc608bf,0x1822fc5e8a1,0x2023045f8bd,0x1822fc5e841,0x2023045f8a1,0x2023045f841,0x1822f45c841,0x2023045e8a1,0x2023045e841,0x2023045c841,0x400608bc1702c050040,0x400608be1702c050040,0x400608be1782c050040,0x400608be1782e050040,0x400608be1782e058040,0x3045f0bc1702c050040,0x400608be1782e0580a0,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x1d236464849,0x1d232444849,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x1da3746688d,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x3b06e0d019a3286208c,0x1de37c6788f,0x1de37c6784f,0x3b86f0cf1943184704e,0x3b86f0d019e3184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x3b86f0d019e3286308e,0x1a233c66891,0x1c234467891,0x34467891,0x1a233464891,0x1c234466891,0x34466891,0x1c234464891,0x34464891,0x38468891,0x1b635c6a8d3,0x1ea3746c8d5,0x1ba3646a895,0x1ea3646a895,0x7a0dc1aa34862094,0x7a0d81aa34862094,0x6e0d81aa34862094,0x7a0dc1b0354690c4,0x1c23746c8d5,0x1fa3d46e8d5,0x1ee37c6c8d7,0x1be3646b897,0x1be3646b857,0x1ee3646b897,0x1ee3646b857,0x1b235c4b857,0x3d86f0d71a43184b056,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x3d86f0d81ae34863096,0x1fe3dc6f8d7,0x1c23646b8d5,0x1b235c6a8c9,0x1c23646a8c9,0x1c23646a859,0xe01b235864058,0x1be3746d89b,0x1f63746d89b,0x1f637c6d89b,0x3e86f0dc1b63486505a,0x1c23746d8d5,0x1fa3846e8db,0x1ba36c6a8cd,0x1fa3746d8d5,0x1c23746a8cd,0x1fa3846e8d5,0x1c23746a89d,0x1c23746a85d,0x1fa3746a8cd,0x1ba3546689d,0x1ba3546685d,0x1fa3746a89d,0x1fa3746a85d,0x1fa3746685d,0x3f0700dd1b43304e05c,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1c237c6b85f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1fe3846f85f,0x1be36c6b8cf,0x1fe37c6d8d7,0x1be36c6b85f,0x1fe37c6d8cf,0x1fe37c6b8cf,0x1be35c6789f,0x1fe37c6b89f,0x1fe37c6b85f,0x3f8700df1ac3384f05e,0x3f8700df1b43384f05e,0x3f8700df1b43584f05e,0x3f8700df1b43586705e,0x2023846f8dd,0x1c237c6e8a1,0x1c237c6e861,0x2023846f8d9,0x1c237c6c8a1,0x1c237c6c861,0x1c237468861,0x2023846e8a1,0x2023846e861,0x1c237450861,0x2023846c8a1,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x400708de1b836068060,0x400708de1b8360680a0,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x3a4648a9,0x3a464869,0x3a454869,0x748e61c832054068,0x3f4768cd,0x3f4768ad,0x3f47686d,0x3b4668ad,0x3b46686d,0x3b45686d,0x3f0768ea1c83305606c,0x4047e8ed,0x3fc778cf,0x3fc778af,0x3fc7786f,0x3bc678af,0x3bc6786f,0x3bc5786f,0x3f8778ea1cc3385706e,0x4047f8ef,0x3bc768e9,0x404778ed,0x3bc76871,0x404778e9,0x3bc74871,0x404778d1,0x40477871,0x3bc68871,0x404768e9,0x3b4748d1,0x3b474871,0x404768b1,0x40476871,0x404748d1,0x40474871,0x40468871,0x800ec1d034058070,0x800ee1d034058070,0x800ee1d834058070,0x770ec1d034058070,0x800ee1d83a058070,0x800ee1d83a0680b0,0x1fa3d46a8b5,0x1fa3d46a875,0x1ea3545a875,0x7e0f51e43905a074,0x1fe3dc6b8b7,0x1fe3dc6b877,0x1fe3dc5b877,0x1ee35c5b877,0x7f0f71e43985b076,0x7f0f71e43986b076,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fe3f47d87b,0x1fa3ec6d87b,0x3f87d8f21d43685d07a,0x3f07d8f21d43685d07a,0x3f87e0fb1e43a85d07a,0x3f87e0fb1e43a86d07a,0x2023f47d8f5,0x1fa3ec7a8ed,0x1fa3ec7a8bd,0x1fa3ec768dd,0x1fa3ec768bd,0x1fa3ec6e8bd,0x2023f47a8bd,0x2023f47a87d,0x1fa3d4768bd,0x1fa3d47687d,0x1fa3d45e87d,0x1fa3b46e8bd,0x1fa3b46e87d,0x1fa3745e87d,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x2023fc7d8f7,0x2023fc7d8df,0x2023fc7b8bf,0x2023fc7b87f,0x2023fc778df,0x2023fc6f8bf,0x2023fc6f87f,0x1fe3ec7b8ef,0x1fe3ec7b8bf,0x1fe3ec778df,0x1fe3ec6f8bf,0x1fe3dc778df,0x1fe3dc778bf,0x1fe3dc7787f,0x1fe3dc5f87f,0x1fe3bc6f8bf,0x1fe3bc6f87f,0x1fe37c5f87f,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x4007f8fa1ec3b86f0be,0x4047f8fd,0x2023fc7e8c1,0x4047f8e1,0x4047f8c1,0x2023fc708c1,0x4047e8e1,0x4047e8c1,0x4047e881,0x2023f4708c1,0x404708c1,0x40470881,0x808fe1f838060080,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c690cc196,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f03dc7b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x7f8fe1fa3f07d8fa1f03dc7b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0xca814,0xca894,0xcb816,0xcb896,0x199,0xd2824,0xd28a4,0xd3826,0xd38a6,0xd4828,0xd48a8,0xd582a,0xd58aa,0xd682c,0xd68ac,0xd782e,0xd78ae,0xd9832,0xd98b2,0xda834,0xda8b4,0xdb836,0xdb8b6,0xdc838,0xdc8b8,0xde83c,0xde8bc,0xdf83e,0xdf8be,0xe0840,0xe08c0,0xe28c4,0xe38c6,0xe4848,0xe48c8,0xe58ca,0xe684c,0xe68cc,0xe784e,0xe78ce,0xe98d2,0x1d5,0xeb856,0xeb8d6,0xec858,0xec8d8,0xee85c,0xee8dc,0xef85e,0xef8de,0xf0860,0xf08e0,0xf4868,0xf48e8,0xf686c,0xf68ec,0xf786e,0xf78ee,0xf8870,0xfa874,0xfa8f4,0xfb876,0xfb8f6,0x1f9,0xfd87a,0xfd8fa,0xfe87c,0xfe8fc,0xff87e,0xff8fe,0x100880,0x100900,0xc112e1c420817,0xc914e1c424827,0x6f8c115217c20829,0x7d8c11561ec2082b,0x6b8c116a15c20835,0x708c116a18420835,0xc116a1c420835,0x7d8c116a1ec20835,0x708c116e18420837,0x708d716e1842b837,0xc117a1c42083d,0xc117e1c42083f,0xc91821c424841,0x708cd18218426841,0x708cf18218427841,0xd71821c42b841,0xdf1821c42f841,0x768e11821b430841,0x778e11821bc30841,0xe11821c430841,0xf71821dc38841,0xfb1821ec38841,0xff1921fc38849,0xcf19a1c42784d,0xed19e1c43684f,0xb,0x8b,0x13,0x93,0x18,0x23,0xa3,0x54028,0x1902a024028,0x2a03c028,0x1802b02002c,0x5602c,0x5702e,0x5a034,0x5b036,0x60040,0x64048,0x6604c,0x6704e,0xd4,0x6b056,0x70060,0x78,0x7e07c,0x7f07e,0x3203c048,0x3506604c,0x1f83303e04c,0x81042004,0x295205,0x81843006,0x29f52b,0x29f207,0x150295a07,0x8284500a,0x15529fa0b,0x155aa0a0b,0x2b4555,0x2b5557,0x84849012,0x15fab4a13,0x1602b5a13,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x8784f01e,0x2dd5a7,0x2de5a9,0x16f2d3a1f,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x88851022,0x1742dda23,0x174adea23,0x1752dfa23,0x175ae0a23,0x2f25d1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fc5e5,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3065f9,0x3075fb,0x3085fd,0x3095ff,0x31060d,0x31160f,0x312611,0x313613,0x31a621,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x325637,0x192b1aa3b,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x32f64b,0x33064d,0x33164f,0x33965f,0x33a661,0x33b663,0x343673,0x344675,0x345677,0x34d687,0x34e689,0x34f68b,0x35769b,0x35869d,0x35969f,0x3616af,0x3626b1,0x3636b3,0x36b6c3,0x36c6c5,0x36d6c7,0x9686d05a,0x1bb36ba5b,0x3776db,0x1bbb6ca5b,0x3806ed,0x3816ef,0x99072064,0x38b703,0x1c5b80a65,0x1c6381a65,0x99873066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x9a87506a,0x3a172f,0x1d0b96a6b,0x1d1397a6b,0x3ab743,0x3ac745,0x9c879072,0x3b6759,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0xaa403b8084950b010c5424ab184ee01dc16b808505fe0bba557c61f0c6e13d2153c3e9054e1022556c58510be1a1a398c7990afe292a397c72f0e612aae25380cd027e06240f94aa9858a09ec1764aa786ee06cc22d4aa587d61fd2551c209044529760998a5c85ef126416e82f885e70bcc02a82f6954306cc0f94a9f82b605540884a6184f62982133c6870b0e1a1211cc2250472099a11ec2f505fa0c3c1898059044a08f413340ff86a603fa54ec0e306a603ea54dc72d09e91c56053871492ff191432684f48e071bec38186fc8e631cc4164897e950f1a14343861f150d2a6625a8564952f13242b24a958f32208a549c73909e929560078a54952307240f44a8f885e0bba546c62f03be1a42545c62f0d222a263248a878cae13d238cc7190e721dfa4afc50f0c1a001c27a463d87aa0c820dfc63d0c6206fc4af4a85870e04a2338c6850ce21a3a180c0a106012a0e16c82ee9503163427a4a7f8c5e29ca3a9c4bf0ac91af63a986bc94fb168c2f94a538f321f5a434c86914a529ee1898262891b098c246847c90cf219c25187d68a6f03bc29b45218a4214942a94a7987820c8229bc53712c529de0fe811094eb1614432868494e7146c434868494e3160c3c9854c860302dc18082ec94df160c3c7854c94db256429cc53912cd1866052861894d718ac3424a698fba1ed43eb4a678f5a15e23d2c7d90f4a1f72532c6470d11298e0218a618072016252fc6e509c61b9a52ec04300b1296e07180fa94b30f5c1904a5790ba1cf43be4a5590c6294e390877a94a30f1c3f44a4f8e6a1cfc27a46d98db21c743fb87148f1b1e341904a4785e6123c23e40ff81c6033c07f400b80162942387c70f148d292e1a883570fad13a603d84e88f1b0c8c009478b886e10e4190478985b20f7c23e4185830a1e1e1e284068e27032c15882ee8d3725b44b0869b0e2312d4357470f9496293c005ca5314aa296452b400980161e3400446d780161e2c00446d580161e2400446d380161e1c00440078e26001a368c711000d1b3e3878006801f1b5c00746cd8daa003a365c6d3001d1b26368800e8d8f1b3c007469b8d9a003a34cc6cb001d1a5e364800e8d2b1b1c007400380161a6c001469380161a64001461780161a5c001461580161a54001461380161a4c00146118c2e001a307c615000d183630980068c17184400346098c1e001a303c60d000d162e30580068b13182400345878c0e001a2c2c58b001d160e2c4800e8b03161c007457f8b0a003a291c583001d14862c0800e8a3f15fc007451d8006148c005451b8a42003a28cc51f001d145628e800e8a27146c00745118a32003a287c515000d143628980068a13144400345078a1e001a282c50d000d140e28480068a03141c00344ff8a0a001a27ec503000d13ee280800689f313fc00344f789fa001a27ac4fb000d001600384f9000913ce00384f7000913c600384f5000913be00384f30009136e00384f10009136600384ef0009135e26d800e801b003c26c800c89ab003c26b800c89a7003c26a800c89a3003c269800c899f003c268800c899b003c267800c8997003c266800c8993003c265800c898f003c264800c898b003c263800c8987003c262800c8983003c261800c897f003c260800c897b12fc00744bb897a003a25bc4bb001d12d625b800e896712d400744b18966003a257c4b1001d12b625780028003000c25680008957000c255800087730ee400443b7876e00221dac3b500110ece1d9800887630ec400443af875e00221d6c3ad00110d8e1b1800886c30d84004435f86be00221aec35d00110d161a2800886870d0c00443418682002219fc33f00110cf619e800886770cec00443218642002218fc009063e002a18ec009063a002a18dc0090636002a18cc0090632002a15fc2bf00090af615e800485770aec002428385060032140c281001909fe13f800c84fb09f4006427b84f6003213cc279001909de13b800c84eb09d4006427384e600320cfc19f000906760ce80048337066c0024199833200120cbc197000906560ca80048287050c00641418282003209fc13f001904f609e800c827704ec00641398272003209bc137001904d609a800c826704cc006413182620032066c0cd0019032e065800c8193032400640c7818e0032062c0c5001902fe05f8004817b02f400240bb8176001205cc0b9000902d605a8004816702cc00240b181620012057c0af0009029e00280a7000d029600280a5000d028e00280a3000d028600280a1000d027e04f8004813b001404e80068137001404d80068133001404c8006812f001404b800680bf003402f800e80bb003402e800e80b7003402d800e80b301640064057801a015c0074055801a01540074053801a014c0074051801a0144007404f801a013c007404d801a0134007404b801a012c0074049801a01240074047801a011c0074045801a0114007404380860032020c041001900fe01f800c807b00f4006403b801a00ec00740398072003201bc037001900d601a800c806700cc006403180620032017c02f001900b6006802d001d00ae015800c805300a40064027804e0032011c023000100860108000803f007c000401d803a000200dc01b0001006600c8000802f005c0004015802a0002009c0130001004600080110005) ((.seq (ReplayFast.packedGroup 6 0x1b2c35386a5099a130426789770e560d5c52a895d12f225ec4be858b0fe613b42f185e70ba21734064813f038a269437e873b0e821cd439f896f0c421c8c3b284f50a5a259439781e90c361a42397c97b12b207ec24580fb08fa038c1c987828a5b04fc0648977035a14b421281f28c4325e44bb89710da6002434986130dce297c52845cd92d221ac343458b92ea25c438286130c2a25ac36586a5099a25dc353841912b20d5c52a897912fa25744bd872b099e13041668951129a27743be877b0e761d0439a873f0e4625bc27a858b0c42014c09f89a50e5e27122c5c9770e5607140eb81d512d2271434489630b8a162c30285cd0af518864bd896b0d96184c30a86a712b225dc1ab872b0d4a133c26089f10c4225a44e2872f055e1024249841b08fa03ec1c8839301d2258c323857480cf137c03389648e5f1a4c30a86fb0b9e1cba310c977019207a40f98621149e269615789a4949f25ac30986150d961a9426784cd0d261bec39785cf0bc21a424f8c97b12ee1cac4ac81fb084a122c07d840908fa038c07482af0726258c397865b0ae927764b8870512ee1cac34986150c2621ac4b480c9027e07140f484250812103c15783c70dfe1d9437347838aea258a20cc97112ea1c1430a8613083225ac36584af0d49106620c89768a6725c44ba870512a2253434986130dca14cc27e8a4e8f03122c23e45338f0613543c04419883225944b889750e0a1a4c30989dd0dc60f2c29949dd883225944b889750956254403389dd13e21c8c27049c5938a25a24f8c96512e225d438286d300121a4c30986e7079629543f449dd8956254428c84e093ab25d424d89690a362952299c9710da6002434986130dca1b8c39087e8883325c44ba8705059a1b5400486930c26297c39187210e2e25e44bb82b70e5627544b480c90942106429985f913ba0d544d285d90e5e1cf43f949dd92ea003c2c189690942032439582b70daa002430b861513ba25ec3f981c50e5e01dc4d2808506a607dc243817b082e07a40f68177081a04d429b844f12c6153c241848109821ec43a082e70d8a25ba4eec975001e160c39582b700021b544ab873d10ba25742ec84cd06a60d3c2a787d90a6e1ea429e441992ea1c844bc871f12da0adc38287230e2e27544b484a10e56003c2c180c90dae1b4c20c873d10ba257426685d906aa0d4c1a7854b13ba1f5a2ecc6930c2a10244d284170dfa01e404244198e4225e438f896d056e25a425087050e56160c06487250daa00244bd81c5083217641aa835313e2154455b85e70fe52ade2a886930c2a1bfc38080770bca27924f8c9690a4a14a44b0813b00720ddc0d98a7703d127962a8853702ee05ec04245d992d225ec0e284a101921a4c30a8409084a07a40f6813b036e06b44b08525159217644d286fe8bb31b5400485d90fe510664b4897b038a25e44b682b709421cac00780c904f22554001894b0daa253c00486930c2a1d9439d87410e7e25bc20c807700f201bc37d87f30bce27bc2048425092610a40f481ed08fa120402681b5071a11444f2824693df160c4b689790dae1b4c1aa8353069e1f5c2a889dd86f214943d1441992f20adc4b484a101921064204834f13b910664bd896912da09e44aa80031296253c2128493083210a40f481ed08fa1204026804b036a0e342288247018227960ff8ac693bb25ec2c182b706aa1f641c9847d090e02124eac9750e560adc2c0860113aa26f2395c6930c2a0f841f483ed0e5625ea4eac9750a3625f436b86d512a22534435800f12ba26044bd873b0e821cfc0e2896f09ea2afc348864712c60e443d9847d092610241aa834f0fb126f63008581137a25ec1f0886b1389273627687f2938b26f428d86d5001225444a686930c2a099c34384f50c9a1cfc28387f30e0126f628d8951129a2a2443086869303146c435800f0ef91cbe00089510d26185437f86fb0e7e13ae03c84ea8e571cf437f42cd82fe25da164c2cd05921cbc3958980936714dc29e46bd8a0e143c37e42ab87be0aac204456d89aa1af455e40078d0e21544278007157915762b2856d020e1572013c027041a088a4d7c6850f8e15924d2c3e900ee2adc2044293852a0a4c131409993de279c4ef89d7139e271c4df89b1134a26a44d789b3137a26b44e284d9139a268c4ea809913ba27b44f889e49593170427185c28ad315a42c5856489670284259850a9567144c3a4877e89f7032c55944ad89f612b42704633896218cc28549bb92aa255c4dd498f929625344c74999929e25444cc4ac7886e10e421d843d06420ca404f4ac5801e21ac3ec4ac3801e21743ec4117808604c453041138226013408b4ac184f20934112836100421e320f7c1ad019a116c23382ec818f21643cc87da816f028406380b683db07b402981ee957f186c31684f494af212c3d8847c92fb12544bd895d801e295a434c3e907be259c327897a85730ac415c82b712ea25ac4b886cb0a3621a2296c185078a0abc20787f112e5149e00684cf0a59036629380d912c1256e26584c70a5b184c30a86a28a3b14744b0896501b214b21acc35912b60d544ae435986ae0d644be4abd8a22145427a4abb86a2292c3da87dc804b00f40124ab98fda1022153c0cb00ee0a9c55bc41701092ad6021812884730b5c10482ef047a0c3c18982389567) (ReplayFast.packedGroup 6 0x185c34986150446088400d8983002626140548219131a027c10b899306320c6c18e8343132e28c45208a4d0906267400584491342292438a89a7148a289451d8a37145e28ac5108a1b142a283c5048a0313fa27cc4f489e113b227444e489c1136a26dc4d589ad09b2268a153c0e912ee0ac406582cd12e21a4c30982f106b20a9c4bd849907c2102420b842f078e1b9416485d905ca1da417943c792ee0ac4065806701050a9e178835901d225dc15882cd054e25a4253877505fe105c1e384088f0725c434986130dc61f9c1ab43c78d2618541f483ed078e1bfc13b875512dd0a9e178835901d225dc15882cd12e21a4c30a82a706ae12243ba84d909fe13dc27e84170c42194c203840b094e0fa43818a750b9e13aa1abc96512ee25c436980090d26184c37286e30dd60f2c3f442a78c2625c43498a5f12ee03a44a8894d0c2e0d5c3248657054e127c4bc82f715350a9e178835906ae195c07482cd12ee0ac434986150bc20a9c38143598f221e4c1ac47018d4a25aa1abc61312e21a4c52f82f101d20b34380885f0b0a25dc15880cb0d2618543ba81f7082e1ddc2fb85c50c021a244ac84a706ae0a9c55c87030dfe1424275477790be161436b800912a225344ab86870d22129c28181c10c56186c3178961027607cc0e281c312c61ea43b884f50eb212dc42885771002247c2af47718da21d3c428470190be16144b880e90c261a4c52f82c905e225dc15880cb059a185c30a84c3099a13543bb85110e021dc434684a70eea0bfc17682f304ee1d6c52b477581961a4c30a892a8ee31444074861312e21a4c52f877712ee0ac406582cd12a2253455f862f0e3625e44b6849f04f62aa43f682ff0fce020c03386e28e0325dc15880cb0da61b5430b86930c2a184c2fb860109d62564381835709f61e5417f86a504fe0bd43ad82d714ad0bc607489770562032c166897112a2253430b86930c2a184c55b827f05e2127c25184a7093212a44bc896912f6161417b870105921bac39687210dc62a24033808309120bfc31782f50d121a3426a85110bee1e9427587a70e060b5c4b7470192e203a44bb82f1093e25e424c897b094e25a4251858509520ac406582cd0d2618543098a5f0dca019c27080830bc605ec26c84f709fa1a242fa86550cb217844b1870300ee1c0430283e902ee038c29b86d88e031a4c30a884910861c0236cc9590da612ac3d287df09a21e6428e854e89c31a4c30989710dca25a42f184f709fa19c217bc0a70e9e1b62178c97105e2019c0748ab704fe25dc15880cb059a1b5c369808303ee0bfc20b83c7081a10241a9834f12b2160c32982c909fe1cd417689790eea1c7c38b87710fae25b41bc87a309121f6427086e712c61ea43d6897b05ee25ba270c0010ee21ddc3ba897706a625642c186d512ae18044de872b13de24a427089b28e57180431586908dcf2b344b4465392e21a4c30986e70fca18821e3c6930c2a1cac1f083e907da1c4c329897a85e303a455b827f12ee0ac406582cd12e21b5400486930c2a184c37286e305921bac4bc83c70fda25ec1f0840d082e10bc27d878305e2273437e47ed92ee0ac406586930c2a1fb4495c4fb010a01e438147ed92ee0ac417f841712561fb42064ad392d22b460d9813b03cd2b3e42f86550d212b3609a81c303d12b2e3cc87de956f185430986a112d524ae06586170d26185416482f10dfe0aa417c892b05d90bc63b48a4f05e1299625e86be92570b5c3b8892b0e0225bc53284ea87271f5c3ef86990d9a25bc16e803f0726098c106896a8d171e7c1bc896c8b0f25444a685870d15299625d86c08e23185c309836d06de0dc44b689610d2a1c4252bc6c112dd1af62a689588d4f1a4c30a86bc8d431a8426886a68bc317842754a5192d61854309800d099e1a92527c2e50eb625ea4f8c2ef05f20b1436344eb8002254427546c78c2e184c4b686c70d612776358896c938b152c4ac468b8a1e13d22bec68b0d0a15f402e85810a46258c4ac80ff12c125f61a989588f07032c3498615010a13ec03c86fa8e6b0b24390872705da1cbe13d896c8ca71d6c37f452d92c610664ac813314b503a620c89590a5a03a41a989768c8f079c232845a81d325c44ba870501d214642f1872112f21d9c28d896900b614b41668977056e1cac25085d88c3b25a44bc81ad12b204fc0f381fb08ca03e422d8aa701aa0de42b489608bc725c4349861314be1224372458b8e421c7c4bc857986da25b2035c06900d6004a270c951129a191c32984f481d303a44bb44898956254403384e088270e441c989630a3e1f62074c97112ea1c144ae897b14aa25e4296841912b20b3415b872b06a625f42c5813f082616140744413838a032415b81e9084a1022074c9750e0a25744bd81c512b204fc0648a5512f225f4395800f12a2253443589810ef61d0439a873f0e4613d420980fb01c603a44b186470812109424981f314ae06cc2bc855512c1104e0fd8489083607cc240844f0825162e4ba870514aa25e44be895906a61cac15b800f12a225344b4886b0b0a26043bd87350e7e1c8c27a85e30b16106c20445e392d204e4099896112c61874532458b92d2099c4ac80f901f6038c4b186470d1218742e28961019e2592296c41912b225c44ba8705059a1b540048951129a1a4c30a861312d6))))) ((.seq (ReplayFast.packedGroup 6 0x80c364833d0d6611843ce819f02262582084c0e912e20a9c38280cb12ee0ac41668707014e097c4b78ab111ba235c47583171222240c4b5827f1122233447788e1120e236c36980010daa1a4c30a861312ae0d3c1a3834b06aa0d4c51c8a31113625642c18109061a0bfc217831105fa020c042840d00ce01e403780730636223c37c89870dc21fac04e82c912ca042c4878979077e0b1c29281690fbe1f6426284cb09a2152c2a786010a6e25a4373853d15a2059c336856f03da06dc2b5416792d225e44b286d7001225444ab877110a215dc3088563100216f4227859302ce07b20b4c583089225b44b2852511ca22bc45a8901111623cc47e88fb122a22dc4aa80031296253c42f882b105e23144b486e7121623045688169009a17643d08249048e08c400d878c8bb3228c4b188a71182160c22488d3112a23cc47e88fb0c2e233c34988d90c2a232430988c711ee1f7426284cb0aee15d42b285570a6e06dc44f8897117621d20b4c96915a2228c3738963114e231444a8965115e22d4480888b122a22dc30b88cf0d26236430a88c90c26231c004895112ae07a40f3816902ce06dc22a8897115622f42de88f510f6164c2aa88a0858f25e44b081c710be2b4a0e3c9790dae1b4c3ef87d90d161b243d1410b92a2253430b82f70e5a1c9c42c844512da1f7c4b08117101a258c428866b0cc213d2084c971054e1c1c4b5897706a625641a7858306aa0d2c1a382cd01d21c14053825f12de0c5c13f82b1019625444a686170d26184c176871305920aec16f83cb0ba225840e3885f0fbe1f6426a84c509961b244b682c5058e25e417b81090106019c3708809102e21442858a888213217c4b0858312ee255436b80031296253c4a68957012a105c08b840d12c619544288577101e1fe42af810b159e0424300809f12ca0ca453c41c792e225444a686170d26184c4b4813b03d2079c0e381b3035225e44b282f710b21e943f1884f10a2135426286e10de61fe428b84dd09e917462228979155225b4224c6c90f3a1f72222c85915950f2e4bb89710d26184c0fb842501060f1e206836180ce0c6c370425f92d609fc4bb82b10196185c30a86130686097c1a7835506a625642c186990fb21e94362885f12f212fc25e89630dce0c341768aa90592277212fc27f05621024213842f0446097c3894317814e03a44b882a70e0e25ac13f870512ee0ac406582cd0c2e1a4c30a8317134a102420b842f010a1c4c03c875b05ba1be44b7884506871b0c26286ba862f029c0748971054e1c1c4b5827f0e0a25dc15880cb059a1b4c00086d50d261854309834f068e0d2c1aa8353147228c44ac858305820bbc18682ff085e0c4427d8083010a1034033807900de01cc18d89870dc202741648965062e135426886c912da0d8437c8831108e21141a1436192da25944b882c912b2160c426884b106e0d0e3ef83430c0225a40e281ed03d202c4026813b00d6258400d87a1048d0d0e4ac85830a961ddc292896912c2071409d81e8862f1a4c30a83170df2212c41b87d8862f20c442287d885e3185c30a896f0eaa05b2160c6170c2a1d6c16e81d192de05b63d386990d85029e0748971054e1c1c4b5827f0e0a25dc15880cb059a185c30a897b09320f84178840906a62564053806701060bfc38982d905ba0b94160896f0d321b0426084bb09d6173c2f28a70814f25c44bb897b07c20b3407482b109320a9c382870705e2103418d896b08120d4c4ac834f0b061b4c1a58a310daa0d1c51c835504fe032c00086930c261b8416482ed091e0bfc188830f062e13ec041808500f201bc0398987013a259405382c103a20efc1d7816d12f2120431281c503ae25a430088650d1907464bd824d03a10b064ac897712f60f8436a80090c2e1a4c30a82dd05ca25bc37c86990fe61b042f385d1050f130453841d192f62554001894b129e121424081d503a2258c3d883b307120c8419183290026018404f424d92e22554001894b129e095c190843906c20d744bc83cd0e4e0f444b6824d0036004a12bc9550006252c4a7832307aa004c1e68061158d029e4b886930c260c6c37082c912f60f8424c896b04fe2554001809b05aa01ac00d82250686029c21d84450c7a0f32053c0a712f62554001894f0d26121424081d512c61ec41d9825707120b041908339050d0ece30b861512de1a645324343814e25ec1d883bf075e0b044bc848504ae25bc34c87af0f4905b64b2897b07c200244a88957077e0ebc1d98979090207140b689690b26180431785be863b25ec4aa80031296253c1e68321158e0e24242406b92aa000c4a5894f00d502764dd898f133212ac004806300ca0f141e0898312f229344c2872d0e3a002c4c689a31492264c5218997147e267451b89a1145e26ac51489b51446270450e89c9142e274450889d91416278450289e913fe27cc4fc89f713fa27ac50189e31412276c50789d3142a272c50d89c3144226e451589ad144a13c404e89ec86371f9c1e5896485e325dc4bd83e1093225ac13f82b101961b5400486170d2618542498417084e10bc27d8083010a0bb4389807900de01cc16480b305760b74172896f0df21fcc2f385d102da0bc41a9895906331a6453884c10d810bc6000898712f625ac4dd898f1332255436b86d3000612ac4a5894f0012) ((.seq (ReplayFast.packedGroup 6 0x59e00680a705e225dc05283ed07ce0f6c1f483e101d225c4153870712d609fc38282b101960b3434986150c260c3423382ff085e0c4417e830f01060214033807900e605ac37c875b0eaa059c2c287d90fbe1b244b680470f3611144b081170072258c0b486550592215440486e0808f25b44b5827f12ee2554001894b129e25e434582c502d2011c0268033016608f41e2840708c60d2c10e8ac082d325b44aa80031296253c1238249003607fc118878c82cf25a40f481ed009a017409d80b10fb21f7c4b086c90f421e644b68979058a06b406ec247002b006c035400d814e0bc405280e912e20a9c383896b04fe1c144bb82b101960b3442c885f12f2037400a800d00ba160c28f87cd021625644b18305153903764b5827f12ee0ac4065897106b21f1c3e8810b05fe10bc1878083080e08841e2801b01b9042e30b861305da2aa416486b312d903764b8806712d225ac18682ff061e0214013816b00d602c40f64015814e217c4b4885912f225dc05283ed07d203a44b882a70e0e25ac13f87050562241c06582cd11b61a4c30a810901060214033807902d6222c37c801500e61d6c177830d03da02c40d6806a802b18541f6869307d20ac406588590212021403c86f90106006c0328015115e03744b2410983ee0bfc2e882c681bb217c4b488c510b225e448783ed120a0fa446e83e1122224544b5827f1122233447782b111c2032c45b86ef0eb61d5441a882d111e23a417788d712160c3417f8311061e1b9c56882c7010a0884224817507fa0d4c4b688b511fe226c4ac82c50a4a239412383790bb1029605380e912e20a9c383896b04fe1c144bb82b101960b3406b86d300021b543498613014a1d3c3ad87550eb20bbc4b7830d05fe10bc1888083010a1024206806700de01cc1a7834706960d541a9831b135a261c51c8a3112b21b842c182c9013a25940598a3f146e28bc04d801b01ba03dc42c885f12f20b1c4b4852508922b444b682470e660de428185010ac903de3ec87df0d9225b412383790f3625e206ec83310921ea407b8962813700044c389bb131e2664255898300d6261404d898d144a264c51589971442267450d89a1142a269c50789b71412270450189c913fa27444f989d913d2278206bc6d70012290c3878a491482002c18f8a4c816702bc00a806a814b029c0748971054e1c1c4b5827f0e0a25dc15880cb059a255400180011296253c30b86930c2a184c06b82f10f6a1ea4558896301260374041808500ce01e403786f9108603dc00980a5015208141a5840908d21074213842f04420bb438981ff059202cc169896d0dc201ac04f86c9021604163cb86b281ef25c4033804312ee0ac40658065002a259407b82c905da0c3417e86e714ba01642c28959026204d430089610c561a3207bc97712e2185c34986130dc20c6c3f1840d12f210542178aa900b225b409886c912c212d435840dd808609fc4bb86170c2607dc04a82ff082e1b9c1768409081a1614164834f06aa03da052c6d31462000416680e9019625dc1588971054e1c1c4b580a70e0a035c17887a912c6024c02187b504fe1b5430b861301ba0d3c1a3835506a628e44ac8583014a020c0fb809505fe105c37382ed081a0b2407bc31b01da25b436487d70d621e7401d896102620162076c117155225844bc87990c6a208a049c073041a03b40428093004902964b8806712b2029c16680e9054e1c1438380d705e21ea44b18043019625dc1588ab10f561ed44b5827f12aa000c4a5894f0c2e1a4c30a8613002602a407b82ed0e260b2415d80b305be0f2c370809f0dce0c6c05281cf081a105c20f808500f21be442188390e2a04244b08131020a04aa084c94d12a22af42c186d300121cac31987e909ea1e6428b84c50fad03de000898712e2019c16680e9054e1c1438380d712b2160c05382f10f52258c02180cb12ee0ac4558896b04fe1a4c30a8613061a0bfc21782fd0dce0214206807900de0c6c37c86e1108602744b2806b0c0202bc3bb8059099a04c42a5852512c1037605382cd01d225c415387050e0e035c17887a912c6010c065897705622ac43da896b04fe2554001894b129e25444a686170d2618543098409084a11a420b8415083a109c21786e701060214110802705da1c4c2c2806700f201bc00982c9057602cc37c80a9040a1b8403588431072027c1018715014a042c1208117157a01644b081350c6a1a2206bc317014e03a44b882a70e0e25ac13f870512ee0ac406582cd12aa000c4a5894f0d26184c12f896f156204242048417084e10bc04180850446088401382ed0e26019c037825d00360b2415d80b304aa096c00986e100d602a4145809f051205144b88977063625544a78003129625ac13f8409084e009c110801b00260b4410280e1064610bc17680b30592088c10584350862108420e841508d2185c08582f710b21f8c06b89610f3203741a081ff02c6069c16740dd92c215fc4aa86d7000600243098203047e090402c80f701ba058c0cb819907760d9419040f78da61b544ac879502821f7a06ec95501ee036406e40d792e21f8c42c80a5000625444a68613034a058c06b80cf0406256453081170b0604ec4b189690caa2af4428880b0d11042e4b889770636006c36980030012185c30989790fd22aa40d3815d12da) (ReplayFast.packedGroup 6 0x22fc36f831b0f2e1e643cd888b0a1623fc46988a50a3a158447a84cb112a22843d288810a92226a04cc4a7093212a424f8979018625a42c280ed014a17ec03c860112c625444a68a8909ea1a243fc84cd09aa026442a40ed92a2253455740c392d216144a8894d0f52195442a87f9157a13d431b8688812725a42c2896b12ee1b4c36a895906a61e5404989630f5219540398855101e1f7a049c95912d609fc30b8613008604cc07180fb060a040411682f500b20884164803b048225b43cb86ac80e71614061406f81d225dc00684a3094e25a42c280a705e2185c4b8849f12f20bdc25482a70e0e25ac13f88cd0e0a23bc15880cb059a1b4c36a806f0de61bd41f687eb11ba01cc31780a50c0225641a987950126258c061c7a90caa1e9426a8688812725dc4ac835312e2000402180930266038c07d810308360404041840b00b2019c0b080b2814b25a44a8894d0d1a1a1428a8a8880e725dc25389690b0a127c4bc84a90932032c4b88951129a01cc26684d50a2a2af454487f90c3e214434687a90c0a258c03c809981321edc41286db105102664b284a712d21614255849f12f21b4c43387970f3225b44b0851d022e04c42a7810101fd01e64b180010daa255c04c4073916a223c4bb83ed11d6128c25389690b0a12ac4ab8001093e25e425482b1019625c436b86d30daa00244a8894d00e62a2454386890c0a187c31a859709ea147445680a30a2e131426084bf097612dc46b88a912c61584450807906aa0d4c2a7809981de14f203cc6d3095625dc24f8979094e25a425484a30b0a25444a68a890d1218d428e88950c7222ec45289710912222c4608a8712ca22c448189170932244446188fd121a224415888e1120e22dc46d8617119e1a4c46c86151192184c46388f100f20b24393881d1022239446988f710ce1f6c48585450a921eac44c889b11f2221203cc63512c225dc15880cb12e2185c349861302d61b842058817082a1ad408b896c80e725a42c2897912ee028439686370d1220ec4218655104e20944b186df06361e5c3cc850b12da258426581170f4a10541ac840a80df03a44bb800d094e25a42c280a705e2185c4b8849f12f20bdc2548499054e1c1c4b5827f0e0a0ac406582cd0006252c4a78951129a1a4c30a806f032e193c32486590cae2a2432a86f9157a028431b896300ee0fa427d82d7041219c402180c302f608ac15082ff05ea03041118179053e0d4c15e83b912b20a14300828d12ca051404f406f92d216144b88951129a1a4c30988530ff22af455686890b8a18dc408880b09121b82006c977014a0fb41f483e1014e25c415380e90562032c16686930c2a0bc4006809900de1be403c84eb01da02140b781730f5204bc4b18137150901be04c8971054e1c1c4b58977001a0d3c05382f101ae1b5405283e7147228fc074827f0e0a0ac406582cd0da61d3c3ad82ef05fe10bc1878083010a101c013822100de0cfc4d68a3100e628dc51740ed8e0e25ac13f8705019601e4377808503320bfc076409992e20a9c383896b12ee00341a780a705e202941f683e907c203a413f87050562032c16686930c2a184c26c84f30eb21be403c81970a0a02140fb8095020608ac17f83a3082e088c1768713080e096c164831b0dc2122404c89630f52213c076c8590f9e1f54085897881330bb416481370dce0e7c42f80ed08a625e2006c0a705e200244bb80a507b629340058a490daa0f9c51c83ed07d20f840748971054e1c1c4b5827f0e0a0ac406582cd1376263c4cc89550dae000c000894b129e1a4c30a800d0f6a1ea43d589630086024c4c3898b132226544cd899f024e1d6c16982df0df201e40cb808510a607dc04a8103025e0bfc20b86e705da0b240b384eb09e213642798505013228944fd8a01140e28345098a19143e289c516810d12ca03b44bc8801059611342218441080e027c1a58329064103b62c28951129a1f8c545862f01da1804344896d12b204d436487971496296a086c58512c625dc15880cb12e21b5c36980090d26184c0b5840706960d541a98a3112b228d451e8a45148205c424486e10fd2202440587d70d12132c3648135038625b4530812b12c204342b341718b0a1b5c0048951129a18045458aad124e20020b5c97112a22534349861306360f143708979091216b454541678b0a258c4bb85cf0bca05bc0b98129026204d409989610d0e1a344ac84cd0c5618d453889650f0e25e2093c001059a03a40658977056225c4153870712d6029c17887a912c6024c02187a70f56002405283db149a002c52486d507ce28e41f683e904fe1c144aa86d70006252c4a786930c2a255c177830d05fe10bc1898309061e1b9c041808504ca161403c806f02d605c40ba86f90252049c29e874f0eb204c40998363135a25844ac8a41148a28f45198a2f00e60d2c1aa83210646004c03289650a4a18042a8407392e2019c000898712d625dc36986930c26101c110831b067e006c3708a31013a026a006c0d70daa25dc05283e7147228fc1f683e907c2029c0748971054e1c1c4b5827f0e0a0ac406582cd0da600043498613001a06643a7875b0eb20bbc17f842f061e059c041808506b2019c0378073080e08844d6898706360cfc00d86e1146228dc04e8a2f0135066634986150df2213c0cbc5070bc1))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x7140f6844f0902120c13587b10765057e4ba800f12e61dfc3ec87ad12de08241748298829314942c1800f099213343bc854b0a9e1f642d485710ad5014e062800d12e625dc1f4817f014e0ab44ba89710dae1b4c4a8894d0dd21c8438f87170e4625e402981f7082e02641a7835312b2003c2c1814900b6132428d87730a2625a43eb84f509421a2c3d1840d0dce2b443c189630912155429286230ad50526053897702fe25c44ba872112f200344b983e9055a014c20b8099069e0d4c4ac8583001e1c8c38f86e9018a1b5c369814912d221ac3eb868b0f4605640aec48906ad05663008a6a829300344b980a7055a25dc0bf83e912e225d437487230e4225e4029841701320d3c1a989590b060d1c128817b090e07dc38f896d04f21c94062809300ee0324250840d0f060efc1e2848902b218042fc859b0dce258c0a487a915850526373896312da25544a7897b038a07a40f68179009a068c22a844f04920524240848306be0e7412c87b1073105664bc84a101920d4c4ac8583001e05fc082886b10ba1b9c568897b12c625840e2852513ca051e29a8550820b25e425080c9069e0d4c4ac858302fe1b5c36987d90fae27bc34587a30a6e149408286e712c61ea429a897b038a2792082c72b03be177c0bb4053801a25cc4bb817f014e0ab4049807700a60d4c4ac897501de160c4b887230e2e1ba4043808500ce03241ab89690c0221ac4c085cd0b0e1a12077c05b0109014e053897112ea1c7c4b682790e4225e4374800d12e625dc1f4817f055a024c04c841b084e014c11082230422059a073c7ad0765014e062800d12e6029c15689750c2a184c36586a9095e014c4ac40c592ee029c1aa817f001a25cc1568975012601dc4b886170c2a003c07389590f1e05ac37480c500b6130c264876d010a1b1c115815c818b25c44ba816b0dd2039c4ac85830f1e25dc0538355001a25cc1f4817f055a024c03b86930c2603bc07a89790132105c2138085010e015406480c500ce088411189690dc2006c108886b0c0201ac2db868481eb25d4007897712e60ab44b886170d26184c43187e30efe1b8403384dd010e047411582a1082e102c04c80f5028e04144b6414792e62554001894b129e09e4110822304020cfc1088209002625bc1e88747079a0ec414d40f590c625444a685ad0b6a057c0ac88271046257c3cb87990f3617344b68961027603ce01c811081df25c44ba816b0dd2039c4ac85830f1e003c4bb80a706aa00344b983e902fe0ab4049807712aa000c4a5894f0d2625940b788630efe05c424984170846109c21680ef010a021c2a2805501920194110822312d2084410782090bf6004c4b78323051603d439b87450e861d1c076897b05361a240eb817702f203cc0a38285057e120423d849707161ebc19087db03fe1e5c4b64171855a05bc4b2897712e2255436b80031296253c00489510d26184c205809906360f041e486e100ce122404384ad09b613bc27e822b0d8e209c13c822104460804108820f0412004c4b783230e860c844bd84470ffd05be4b2897712e21b4c00486930c2625e404c83c5082e1fa404380670dc105ae07389590f1e25dc0538355001a25cc1f4817f055a25d40498971028a1c8438f897912da026413c84170836109c11082230422059e4bb817f001a25cc05382ad12ea024c03b89710d26184c04280870036016c06480c500ce25a403586e306ae21ac2d780e90af905164ba89710d26184c0b3862081cf00344b9897707d205fc0538975012601dc4b886930c26039c4bc8721028a059e52a86e514be13dc244414592ea218c4b88721001e25dc1aa8973055a1b4c36a86170d261854309869d0f2a15242c180ef0812102c18d86e100ce021c11582a1028a1dfc26184c90d8e057613c82230412295a0a2c973055a05144b4849b12f61d2c3a18299041225ba0a2c973055a043448e849b053225ec10481278e8625ba086ca7314fe03fe27e848881df25d4431800f055a105c213808500b60154064877f044625a42e68a730a1e0824076873712dd039e4bb80a706aa00344b983e902fe0ab44ba809300ee25c436986d500121a4c3098099082e109c07387950a92160c042808700b6015406480c500ce0884111896900360844435806b0d0a0f1407486e90dc216dc40d87e881d325c434986130dc616dc1ab40e792ee05fc0538355001a25cc1f482ad013225d44b887090f1e014e20d841712ee05fc049800d12e601dc0298970814f25d4049800d12e601dc4b886150c2625ac3658709156e1a9426684af12b205f452a835912f225dc1f482af0132105c20d8053810a021c02980c500ce03ec07c835701ce00640ae806a813310241e7840a812700b4015802912b202264b586150c261e3c36686a2801b25c430a8613001a00ac014896b12b21c1c3c786a080df019c044400d92e2236c30b88cf0d26236430a88c90c26231c36b86d3095600244a8894d12ae0b3445b80e90196241c4bb82b111c20a9c382870711de23344b58891014e003424f84a3094e1264254890d12f223f446189691222245c17b82f10b0a01bc37786f10dda1d6c3aa8759111e237448288e911ae024c06188a901da22f405286010bf622c445a80791132026426d80a10e5a14542cb88e70d1222b441f88490cb2242c413882511f6) ((.seq (ReplayFast.packedGroup 6 0x1e61a1896e80ef1b2c34b804880e71d2427a4049833225ba006c971001a25cc03b80930092032c154817512ee0fa40bc807300f2023c25184990952129c24f897b12d225e42c280850e1a025408182a105fe1b3414d81d701de09dc1ac82f5057a0342077c7d70fb21e5c3cc87a912da258408b896281a300344b9897707d201dc02482a902f2032c049817500e6023c25184a9094e12644bd849f12f20214150829912d216144b880790e1a040c0eb821501de0a6c366841712aa000c4a5894f0d26102c1d882850516004c124878f12b210644b187a9018e25840688251827203e2124c6cd0c2a184c3ec86a30f5212bc29641d78d9a25bc07387a712c61f641ac878f083103be36689730d3a03bc0e8c7d9034b1e9c4b7408f92e20034049804902ea25dc039807912e605e41f482a9019601dc30b8613010a1c344d282a105fe1b341ac829905e60bbc10f82c904f6256c4ee407992e60fa415480cb00ee185c30a87090ede25ac0428487054203bc4b783430f4e25ec24c81a480e700344b9804902f225dc1f481750552032c049807712e2074424f8979011e021417f807305921c9c39782f480e701240658093001a25cc03b82a902ea021420b82a112ee0fa40bc81d1094e25a42c2849f12f212644bd84a9094625c4349861314be194c2f1840b0a2a18dc1ac84e10d122adc03985f501de0d4c03c896f0f4e1b62047c97712e60aa40bc81d1093e25e42538969093225ec25480cb12e21a4c309800f0e42146c32986e50f0a019c3a1808f12de0a8420b80ef08160d6455b41d1819625c40e881d705920be4179827b04831c7c4b6417985b605e20ebc97712e21a4c30986530dca10340338417011d0756164876902f20be20e8c97712e20bfc217808f081a073e033878282f3185c30a82d905ae05e20e2c03b13e106964b9897b07de0b64077896f01ce1ebc0d28962838725444a6871d0e5a2a220d3c96912e21a4c30986870d1a1454288848901da1c7437041a583aa11f20d1c04304e2098a0cfc6bf12dd03be16b80ee83332a8c4b541978c2e185430982ed05de2aa416482d705b625b44b786950d6212fc360417f81ce258a0becabd151505ee30b861505da0bd424e82d705b605e60e8897a81cf039c4b7417789322a0a0bac17f12ed05ce4b48951129a2a240af41718c2e18544b787a7068505ae26184d50a221d840a4415f92d225444a686870d1a186c55e413380ce022a07ac7a912c503be104829881c715dc3088850818b0da419040a792ca14944ac408783ee079a029c69710c21d0c3bf404980a60314006897312ee0fa40bf80a7055a25d4049807712e21a4c30981450e1203d44ac83530092258c09980e301f6040c20d808706c2102a024c97706a625d40078973055a01240af896f04ea0824111822b084e03bc204886d0efd057e30b86150f5a12f436240498a3e25dc1a9800f12e60ab43b580490e861eb44bd87e10fb20ecc1c189490502125c0a08105881210cc1cf40f592ea25c402981450e12003c062800d12e625dc1f4817f014e0ab404980770b0603d44b4851b10d61dfc082896300921d1c3d68ac507660d3c140820904460a8c14c404992e60ab44b7827504120ba414c82a1054a0a8c042822300920d3c13187b10fb104164ba800f01ea25a443580530a361dfc2c18971028a1c24062800d12e625dc1f480a7055a024c03b810504ea0824174804305320a941518223069e1f6435c839704c504164ba800f01ea25a443580530a361dfc006897312ee0fa40bf80a7055a024c03b88d512de1d1c3a1897b03aa041424b838502bd04164ba800f01ea25a443580530a361dfc3a1897b0e8e23a43a287370b060314006897312ee0fa40bf80a7055a024c03b88fd0fb21f5c35b87af0f5a23e40af849512f21e5c3cc810512da00e44b0415f92f625dc4b886930c2611f42438493078e021a082c8a9117e244c4ba80f512d221ac48b851b1186160c4b88053028a224438488cd001e031447984ab001a25cc4bb83e9120605fc45b8907014e0ab447088ed00ee223446f88db0c2e233c34988d90c2a232430988c70da6253407687970f321e6c45e8a750d12234c45288f50c0217ec458851d116a01e433788951132136c30686090c16122425c890b115a228444586e109ae0c6c40c854711fe243444d887e81eb160c4ba897100a60514384800f018a00344b9897707d205fc05382ad012601dc064808503ee025411582a1082e0414431816b0efe03d44b28171069e1f5c0af87970f32258c4b68961038604d413c8039035201640f98043093625bc0b7c74312f505ae431800f12e6130c264876d0d8e09e40a4820905320b9c4bd8223069e2b0c3eb81678f521e644b18961026a298a0a4c6170c2a295a07ac97510c625c40298145012600344b98077014e0ab44bb817f019202141508095090e1c2400780c507d203d43bf834f0f4a1f5c0af87970f32258c4b68961038604d413c803900b2010c4b787470e861ebc4bd849b08f904164ba897100a60514049800d12e601dc05382ad12ee05fc0648085082e0a840bd848703ee160c00780c507d21a4c309897909420264206834f06a60c6c1e286e112ca052428d886b0c021f5c0af810512c61e740e18135154225820a4c58312ea1b9c568896312c205240af885d12f6) (ReplayFast.packedGroup 6 0x1c2c14089530bf6256401481410bfa0de41ca839f033205ba1b8c0d106fa25e4124809285af0c7c071427d80a625dc007897112aa000c4a5894f0286063413e82810dd21c14385870912a625cc4b580c906e200ac1ca8199044608844b780e702de08441078963073e03441be833d12f2024c431820106ce090c1b9801312c20c8c1b2832106360f64203841500b201140a4874312f60724147427d92ee014c0c689710d26184c4a980c904fa297c3728653028a019c49f82b10c06101c20b8083005a00ac044427d92a603244bb8053031a050c006896712e225444a687230e3e1c5c2c5896d04fa0e9416b8385073e130c26987670ee6144c1cd825502de13d44bd83870cba258c2ba85cb109d0e964a98053001a259c18f85f912b200a44b8871f12da09f42fb872112f2162c38b8723019225dc0c68143001e25444a686150c2625ac5288ab70d4a1f4c3e587bf0982131c1d2839f04aa05bc4bd838712c6198c2bb85750b962154427861100e50e164a98053001a259c18f85f912b200a44b887210b1603244bc8725028625dc2fb83b90e3e25b413e8599031a003c15b82d7073e09541e7816f12f60e1c42e895d12c61df44b986630e9208240828385084a105c21381e7010a020c11381b500ea019c00a438592a625dc15b8959005200344b382d30812040c11583eb01f6088c48d85e880a725dc007800d12ce25c402989690b0a21ac28d85cd0d0a193c3258651076625ec4b18255026e254c07182810e0a1c2c4b9886905221244249839f081203441d1897885231e2423e82eb0efd0a3e4a9896b005625ec4bb82ab072a124c20b822308fa0a4404240e392a625c434986130dca13f42f1405380a603244a94053828625dc4b889550006252c4a7800900a6038c1c282810e0a1c2c384895312e625ac0c5837100560e5411182210332084410780e712c605bc1cf80d106fa0cf44bc809310c608041b3837300262584191836506420c6c3f183d9080e25941e58417086a079c0f48085010606bc0e4828f029a20944bd87fb077505be4b786170c2a0e6c12a816f06850e160718977001e25c434986150c26297c372865312ca060c4a9814500ce0ac42038417010600b4015870081c7014c0a18977001e25c430a86130dd21c94391871f0e2e162c390896d12f209f41dc896512a6062c071896b14a22adc35287cb0f1e133401684c7074a0e7c1c282b1079d0e1612a897b12a625dc1c2895d055e25ca1d2c959074e0e940f38ad101f206dc4b0852b0ac9038e4a989710e3e25b413e858b0e2e1c8c3748977001e00344b38951129a00ac15b82d7073e0e6c12a897b10ba0f3c1c284c309a61d9c289814909ea0e1c32e80e312c50f3e12a897b10ba0e6c4b8871f12da09f44bb800d12ce1da40b8838712c6198c42787ef0fd610244b9842f03a90e1612a897b10ba25dc007800d12ce25444a6877d12ba1d243a184f512de163432e838712c604142f785f30fde14d429d840912b2106c07d4105800225cc4a9895109d1014e4bb800f12e221ac28d893f020a1dec3bf82810e0a1c2c384893912a625cc4b5818b00560e540cc896f01ce014c4b1897b070a07241ef82ab0707124c23e4105927e146c4358585028625dc007897112a22534374871f0e2e162c1d9877d12da1a4413e8953063e062c55f873f0e8a1d244b9896f12f60abc1c183df02090ee60d68183078a191a1d9c00d12ce25c43918717059d0ec64ac84cd0a9508fe4a9896b005625d4065897712e21a4c309823e814f061c0c780a687531fc42f541278a6a192c2f5407792ee10cc1d482ab00ee06644bd81270efd0e8e4b485fd030e063c4b289590b0229fa1cec3c5030e101a140c283050225d4384896a847f0e54110823f05da0e6617f842f06c10e564a9897712e21a4c309822b084e0d821bcc95312ee25c43498613074610cc1b0c08306c2101a1b2c97912e21a4c30986e106ca208a1b8c02b074610cc1d4808508120a54111436d8e160acc4ba436992a62554001894b129e020c042806500ea004a1b2c9530c761904244424986e609221b1c95302be069a0c0c2ff061a0604041815703cd0d7e292896486af06cc0db89610a4a16ea1aac53512c50d06292862b0b750ca6292863b0b7504f64b485f700ba050409e813712b225844b185350c960b7a18fc35709fe057218bc96512ee1b4c0048979078a1fa2174ca7d0aa10b7e3158521099a1a3a16dc6170c260db41b8836f0d350b6629d80fa82bb254c0ae897085af0e8c21982d392ee254c4b8802b056e073e04181cf080d03964b1895900021b544ab80e50a7d0b4631a82bc859f25444a6897e859b1fc437d42bd92a22534291897f0d210ab63258962834b14d42ba40b792ea0bac173877d0d2e25ba01bc037016d0036006895281df03bc0d287a484a3033c12842a983521e644b042a78d26185437f8972811f1a2c4ba800f011e1f6a152c37708b50a8e38a829b887e200a146c7b1072a258a145c96d0f3a024a144c2dd029109ae34587e10fbe1b242bc425f8da2250c400425992f2116c553868b12c215fc3eb425587060e140bf42498c6a2582049c6170c26024a10ac5550c31070e0e1885b0d21075e485843f121105d616e807881a3185c309836d06e2024e4b686ad09961aca047c9750b160db43bd84cb0d8d))))) ((.seq (ReplayFast.packedGroup 6 0x2af20adc9530052014c4ba80cb12e20b240158969050600344b38951129a1a4c30a861312ee0c7c158813d0bee0bb417f842f075605cc4b9815b08221fc415386fb0d9e139c2728133157e1b8c3758979039e25ec12a82e5073e1c443af41cf92d2161442f80a482b705cc4b9897712a6014c4ba80cb056225c4164828305da0bfc2178143031e0eac247800d12ce00ac4b4831f0bee04f401485850d2618543c1840109fe04cc0ad84e704aa1c0c37e839f0d9e0b94167848502be112c432897882e725c402989750592254c065828312ee0ac4176842f001a259c0158969063e17dc2c281cf08220f7c1f5886912f62ab442f851502e60a5636886cf10a5073e4bb895300a625d406582b112e20b2414182ed05fe10bc0a1818f12b20eac187848f001a259c0158969063e17dc09e80290b0a1e0c20084ff02b609541cf829510be193c0e78687099a022214ac179001a259c4b485f70b0a25c43c484850ca2112c4bc871d10ca057a0e7c00d12ce25a42fb858512a2253430a894510be193c0cc8173155a25bc00284c30f4e15b20adc4ff12b200344b389690bee16144bd885f0c9e05cc556868d0da21b3c26685b110a21efc2a5414392ee254c01481cf12e100ae0158953031625da015c02b00a625d40668143050625c4349861312a600a414a896514be0ad44bb839502b60e6416dc97512a60ad401480cd001a259c4b882ed05de05e44b9870712d6088c11081a112e625dc006896712e207dc20b81e703d21024203845708ee1fc41a2831b077a0cfc1e683fb07e1056e029897512a6184c4b8802b0d260a544b28a5f056a03340148283072a25dc16d8083010a019c48c86e1017a1f9c0ad42db80a625d44a9861312e200ac349829512ca297c15a80cd00520a0c1ca837912ee050c0068955000607dc17f841705da0bbc204840702f2250418d83bd12e61c1c4b5822304420d1419f82db03e624b422b8979079a21941ea83fb10460c841f8879b07020e7a16dc94112ea0a0c06682ef127205e40068971125e11dc4bd83f110be213c1fd87bb0f8a042c1e6429592a600a4015805312ea03340a18283001a259c4b886930c260a5415a8977072a02d416d85fb0cfa1a0c15d8083010a019c48c80bd0dc20bbc18d842f080d0aee4ac897712e2040c20b8251080e06144b0831b152a25e205ac97712ea254c15a8029019a02d418682ff085e079c0418155080d02d64ba8953056a00a4066800d12ce25c417682ef02f225cc383896b044602d40d0c083010a139c05e40b592e60aec4bb89671296253c0fb841703ce07a42048407016a068405f8477068a1fc41e0809f07ea0fc216dc05312ea254c14a82b5005603340148283072a25dc4b882db0636101c20b8083010a246454780bd801a25c44aa80031296253c0bc89730e0e25ac11182210036008405e8385802601fc03e42db924a16140298975019a00ac14a897712a60ad4014800d12ce25c436b80090d26184c37080670912020c26d84ef09ee13f420b8407078a25e44328691104e193c4a187fe852b254c014802b00a625d406689710d26184c372806712ee194c158827d880e097e20b808282b72a3c203402b92a600ac0c589768057254c014897100a625d416480cd050609f415a82ed060a10bc17f830d0dba050c006896701060214015815b12ca17e42fb89590386079c07d801f803202c400f806a82b700b40f38155080e25da016c5fb12ee101c0ad81c28057014c4ba80cd12a609f415a897105920a0c17682ff00520214041830f060a10bc18686dd028625dc204802b005a079c058801512d61c1c4b9807500d600640e18249895e02220e1c0f912b10056014897102fa25cc38382230442008400a417d80520a5403a8015044d00b6015896512ee014c4ba827d12a60ad44b882c9019a0a0c176842f08120bfc014808501060eac18786dd001a259c4a8894d0b0a250448c802d12d61c1c4b983df10d225ec2f7885f0b1a070c38e872d02f9070e4bd885f02861b5c004897905b60e7c1cd825f10a900b648c8953005225d415a8283001a2554001894b129e24c43868223044224dc010801b002601ac03f809700f900ae4bb805312ea09f44a982b512e20b24066828305da10bc20382ff0052020c1868143038605540f34029805a00ac014808912b1070e4b8897700a625d413e8953056a0b24066828305da10bc20383c512f21c9c4b6872d0e3a10241d586db028600344b3858512822194167838512d61c1c4b983df12f6070c42a87bb0f5620a4124839e83871c744a8894d10221fe455e81c2870b1b4c4bb805312ea09f40008953056a25c416480cd05060bb42178407079228c4204830f05fe0c340a186d5005624c40418085044605541a2802103e628e44c380bb01390d5e1ab896485a71eac1cf42818f3220a213ec97100a625d416480cd05061854309895312ee0c7c0c582b105da0bfc21782d3080e25ac3c186cd0d4a05be26f802d010501de0cc80e680a700344b38971001e25dc029827d12d21614435851b0bfa17dc2fd85f512a625944ac8689028200a416b82810dd21c14385870912e625ac1b8838501961dfc03b839f04aa05bc4bd81990e722acc21380ed030a25e21c2c27d12d2161428d886b00a600344b385f50d1225c42fb82d70dd20dc438289730e12) ((.seq (ReplayFast.packedGroup 6 0x259c36b86d30daa00244a8894d07661a443158abf12c2142439f87490e8a0ddc4bd87a307be1f6c04c87f5051a106c2f582d90f650df617f842f028509664bb8953055e03240c5838100520d8c4b887170e46003c18f825906fa133434f877d057a06640a1896f01ce10943a1896303d207244bd437d84b225dc4a982af0192062c1c0802906c603a44b8872112f21c5c391800f063e0df41bc84d305790e06115842702850df612c80e912e21c844bc87170e46003c18f897712a6062c06482af005200344b38951129a0d8c1bc81f7082e2b440f381e908120aac4b081b707d625ec33482bd09921d9c2898853109e13d430887b70acd0af600782bd0ef90de64bb818b01920abc0148971028602140418425083601d403381e7036a01ac00d801904420dc40e142bd92ee00344b38951129a07dc20b81e908120aac1f5897b12ba1d24334810509ea16342f74259895625c438f896d0e2e1c8c007831f12ee254c0c582af005225444a685850766146c4c086910c562afc4b087490e8a143401c897b12de12e4155820909ae109c34f822281d325c439089790e3e25b438b8723001e25dc4a9818b01920abc01482c9000e00344b383c5035a101c2128469082e109c5538259010625841b1806703ce03a428d82bc847325d436686c90d3225b44b7804304710dce3c486cf04f90dc630a86130f1e1aa21b7c4d50986185c30a896f0f4e1afa1b4cad112c10d9e02e813501ea11121b1c135027e258c4ac80e70f1e0662164c725059225d20b5c96f0c2e1854261816b0d9e1b021b0c5d50b7d0d6e4b48585001a259c4b8871d0e5a0b3c1b141eb826a07240f543518792027451842bf92ca25444a6862f059e16fc348858d157909ae4ac858312f600344b386d70daa1a2c13587d7051a134434c86bd0a6a1eca142c003129e1a4c1db82bf05090d3e4a9808501060da4038806301520a0a174c95912ce07340e489630a6a0ba21a1c89310e50b4e5638484856b25ec4bc89690b0a001c00689670fb21f5c146868b0f12116c32886310d1904b6240812d090900be5638323060200bc00942b3851a1eca141c94b129e10f421d809e84fb185c30a828d072201e212dc4df01050956058806a847f15542bd41a38f32056a0c8c13b0352079a0adc979035a0f140a0c68b08b504f63a187ab0f5225bc4b182090346066209bc95500061e2a085c78103d903564bd89790dae002421f880481a325644b286d30956255c06a852e816f25d405b874b12f5001e003897706b61854309834f06a225ac4ac86cd095e1a8a029c1ad06ad01364b4851b07661732015c063158d001e006896712e2014c4ba8283005625a4026897702b60acc4a980cb0052001c0c885fb06f2073c4ac8713028205e44b98707021609541cf837d01a1042e0ad897100a625d4141895312ee013415980cb000e06440e7871302f225cc383896b00520e54111800d12ce00ac4b485fb12b205041bc85f512f6217c3f582f10eb6213c12d87bb073e034611f8092800f014c4ba8953019625dc0ad82b3009a00ac4b48283001a259c4b8800704aa042c1d581cf030e259409e839f01a20df41b8897910ca1f8c411410b800e09544a9802900a625d4065897702b60acc026802b12d2161414189710c2e185438982e505ba25bc07386990d820d0c4b184c3008a1eec3e181370d0a024c085837112f20e7c31a83a114c22582003c05312ea254c065897702b60acc026802b12d21614141800d12ce25444a6897b10be193c3468aad06e209f44b987eb056a0eac0e7818712ca04f430d8006856b25ec178800d12ce1fac26a802b12d2193c42f805312ea254c065897702b60acc141897112a2253430b871305c2213c42987bb0c0e042c55e82f712f109f64bd802b12d200344b3864f155a1334026858510be1a341b8805312ea254c065897702b60acc1418951129a05e4389842f0756073c0c3818f12ca186c13e813d000f0b4c003427d92b225dc4ba82b3001a259c4b886930c261bd43f7870d08221e3c18d854b0b621b820e7c42f05fe254c014897712e21a4c309836082b725dc026805312ea25c4349861314be1b94329896512a6032c01480670562061c13e404d805625a40298975050600344b389710592254c065802902b61b6c36e82b505da0bfc2178305075625dc1c081cf04aa01340c7818712b2259409e8341073e25841b7837312f21c9c4b6404d801a259c015896900a625d44a980cb0052056c15a897105920a0c17682ff085e0c144bb8381039e09541d5830f06260c444aa80031296253c30a8613010a1024203808307be0f741eb89730e0e139c4b58223044202f4010833f0036004c191807f040a0864190807d0406085c11880b906ce09941cf8947009a05a21c0c953032217dc2fd808312ca25640a0802c839f00344b3802b12d225ec327885f12ee25c402989750592254c065828302b60ad4176842f05fe00a42c28951129a1a4c30a8aad0d1a0e040428409039e1fbc4b984e70df217bc36783878b122af21c0c02b12d225ec42f800d12ce193c2c2868d12ee25c402989750592254c065828302b60ad417683ab0dba1b6c0c7818712b2259409e834102be18bc4b086d10d9e25e41b782d310a1073e4b3897b0c9e25dc4a98951129a0214204807b07d617bc2c48173852a) (ReplayFast.packedGroup 6 0xc1c17e8311061a1b6c003800d12ce25444a6858303c225841d2813b15a207a40f3805912f202c431f80450e5a1c9c03585bf12da006c2c680f7048e13d43cd86670fae20a428b8699107a1bc43b141e192ca0ca4292897900a6079c09a813f03a3051c4b1417d82e60d644bb8953031625c407486e912ea03341b682c902f20bcc233830d000e06444b0857f03461f5c26886cd12d60d4c4ac854b0a4a05f2069c17306b212ac4a9802912e225dc074836d0dd225d406682c902f20bcc17f818b010a01d40388083060e0bf41888467061a1b7436d80070da6255c2c281d112ca02cc1dc8959027e0d4c1a4834d00b225ac36687d704aa25840f086770b76034c29841e192c225942c28977031625c4164800d12aa000c4a5894f0d22070431781f312f21a2c22d845d022204541df819d049a006409181db03c2004a12ac0b312ca1614315879d0f421a444b6824703be006c12a8aaa8773254c014897112ee03a41b686e912ea0334164817905e60bfc0c5808500ea020c36e81d10166259403d82fd0db600344b3834112c204ec02c804507721344257870d0dea1bc40a48043024e258a1ddc5350bd50ee64b880e90dd225d406684ab12a600a44bb836d059205e417982ff0316021403a80830dba074405982fd0db625941a0896102760164022858502e60d64003800d12ce253404483530d7a14d44b182390fae135c28086ab097107462c2817306b225c407486e912ee0db4164897502f20bcc233800703a21f5c26886cd0e1a24844b5817d12f907462c2897712e20b24006896702b61cb440e86910e3a0b3a0bec17306b212ac4a9802912e203a43748975019a25dc1b682c902f20bcc2338007001a259c369808906a6152c35e851d0a6a068c4b187d7026a08e20b9c00112a600a44b8897701d20db43748975019a0b240bc82f305fe062c0428075130e01ec0388083061e0c1417e842f061a1b74003800d12ce1b544a8894d080e10241f583df07ca0a5c4bd8a390e1a0d444b2817d10d207442f7858d02e505f603a802902fa256409f80f903ce0eae00c825482fb1b340038583095e1e3c04487d902fa1ea40588963026a079a1a8c6d306a1074636683df12f60fac00689670b0a21a434885ef0bd616241d58965016618ac4b0813b00b20edc4b180e500861e3c0e843b78a6a14ec07d8958875700244a8895702c2053c2ca43a7826a25d40668029031608e456881e912f20724077897a874b258409d8965000a13bc38d871d12da25e4029864306ee00e42dd852902210e862c685be81e7014c4b2800d12ce25c44a8894d0b7e16ec2c685250a5213d44b08729027603ca1b4c951129a140c27a86250c460da44bc43978ff218a441442ad90a625ea079c96d06ee03ca074c97712e20b24003800d12ce254c01482af01d225a42c2804d12ea032c176848f05fa0c2418f837307320d6455b835312b2094c26684d514e2152c3ec85390a6a14944b1896100860e5c0988117025225b4328871b02bd094e4b48585001a259c343825305590e661878977055e00a41be818f12b206643668371895e0dc21b9c9690b0a00344b3896f01ce1a644b18253098614540a486cf057b0b3c0af425392d21614026897512ee00344b386850d0e140c3278651059e0dcc4bd40e992ee254c157802912e20b2400689670c2e1a4c30980c903160c7c0748359156e0d4c1a389590b06094c4ba817905da0c3423382ff085e0c441878085010601d403d80670dc61e0c375840d12f20fac1ef83d912f6011c4b08ad103662a9c15e845b12da132426a868b0d5d011e4ba89590b06001c292854b09a212bc3eb87d90f3a1e9c023896e857b193c34882598b4217ba129c0e912ee0d6455b835312b2160c18f89530316032415789710592001c00689670dae1b4c00787230e3e1c5c390839913de1f5c3ec89790a6a1a2c4b187a3026a14941dc854b099a130412981e900e607243be814912f605e40ea820900860e5c3d38a7a84a725e44b6897703160324157802912e20b240fb825308ca0214041807500ce1e0c05983a508b501ce09a800d12ce25c44a8894d03ce07a40db81c9159225ec2c6807281d325dc4a9818b01920abc4b882c906fa03a40bdc17b12e903a64bb8953055e03240c5838100521854309800f04b203a426184cd0ece0524354819881d3001c18f8259073225c44a980c912ee0abc0c5837d03aa03a439089790e2e1c8c1c0802907420af409a813f12c6256407384af03310af64b8872112f2003c003825912a60c7c391871701d203244bb82af03160df40ea83990742133c3eb868b156e1c7c4b6802905920af40a1808501061094214807500ce079c05983a5836a091c100806a87432adc0078977055e03240c583810052185430986a90332039c4b18135057a0de21ccc9710e4225e438f800f0dae1b4c2c283b30a361f5c348868b0c561e8a12cc97112a603244bb82af03160df40ea80e90e4225e438b8723001e0e0418f8029000e1854309836304b225ac52886a5095e13343be82d907320e7e21284170836079c0428083038606d403a806707370064035439992ee00344b3897112a22534203840902860c6c1ef81f7020625ec56881e703861d244b081b70a5613d42c685c085b325644b8872112f21c7c4b68717001e25dc1578029001a))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x1c84435885d12f225ec1ef8099084a11a420b841b010a020c03a80670f06026c05b896b156e1e3c1b181c303ce006402b40b792e20b244bb817312a600a40c580c906fa05ec390805110ba25ec4bc83df013211a420b808300ce1e0c04d808500ea10ac212871f12da1d94435800f070202dc10482e7044e080403580b103da116c22f81e7047611c40258268816f254c064897702e6062c1c080e70292258c260813506f1026e4bc8953019206b41a7845e80af06d4035405192ee05cc4b882c9000e034c02f805100aa03a44b5895300ae1e4455b852702fa1ba436d87d9095e25d4120895902f209dc13d848f05fe10bc0c78349069a25bc4b6808501061e9c3d7872700e201d44bd897907be1214206834f075e022612b813680af25c4069895312ee05cc164800d12ce015c4b480890dd225d4120827704f6123c217896d0e4e25e41ce89650bee0dca044c9690b0a25c406980e912d6017c4bb8173059200344b386150c260c7c35285f7099a0134129848f0481015e4b880d301d2254c02b805500a2017c4bb81730592035c36986d50c2e18540c1818b016e1ba436e8975048209dc13d82ff085e0c144b7896d010a020c20384090e4e1c6c038807507be0f944bc897b14720f0c3d38a3f14621afc51b84c1097628bc04489ad0386006404d40b792ee25c406980e912a6062c4b5805500be05cc16486170c2a184c1be86a504821334260871f0e4225b44bc827b04e61df44b780e7016e1d0c35f896312f61ebc1ef81c9070602620c1c97101a6254c4bb81730592060c3748975048209ec217896d073a1c9c4bc418392ee060c4b880d301d2254c4b5805700aa017c0b982c9000e1854309837d063e095455b8a510d4a1e3c266895904821c840ea8979035a0614149c42503cd09064ba817905e507564bb818312460b643be40e984fe09e4120897481a725dc0b989710592001c006896700021b5406980e912d216142fe85f70bf6254c4b2831f12b200a4374897501960bb417f842f06260214041807100ea261c07b835906a60d244b58a390d9a0d443ec840d07be25ec3d387a90f5625bc0c6c96300860a4a07bc9770daa101c204835107ca28e2074c0d312ee05cc4b882c9000e00344b386d50012063407489650bee17e42cc895312b200a4064813f01ee0d641a9896b156e149c38386cd0dd21b743ec817b061a0bfc17e830503ce07a4042808300ea01ec05980b100b201ac00c80fd024a258c29d86650f522a942f440f781a600344b380e912ca17e44ac813f12a6032401485f712ee06340b98971059203dc37486dd02f60c3417f830503ce021404181c300ea0eaa07bc0d3001a259c07489650bf2256409f8953019200a42fb8977031a05cc4b882c912a2253430a861306fa0e040bd800f0e461c5c39080f712f2130c26484cd0ece144c0a484f503321aa4352837903ee040c20b81e915a20da40e184090556197c4b0852b07d625ec42787b709a6159207bc97701a606340b9800d12ce03a44b2895301920df42fc8959027e00a42cc85f712e2003c39081d512f21df41cf8959027e254c064802912ee05cc00689670812050c1f583df03ee040c4bd81e912ba19a43a481050bd20edc07240e992ee034c0c6817312e20b2436980010daa03a41ac895304aa00a406486e912ea0bb418682ff085e0214041807100ea261c156819112c215fc07b86cd12d61c341a58347052e28c451c809d08190ab64bb835912a600a412a818d001a259c2c285fb01ee2564366835312d503a64bb80d3031a05cc4b882c9000e03a44a9802901920954374897505da0c34217830f03220e7420480b512c225e41ef836306ce25ea12ac9710d26184c18f85ad0b5e1b8a0b9c2af12a503a64bb818d12e20b2400689670bee17ec4a9831f12b200a415780c90dd204fc4ba82ed05fe10bc182802d0105034e4bb89710592001c00689670dae1b4c07486e90db61b741b6897502f20bcc233848f085e034c4b482530b0a14544a9835b099a13544bc817306b21f5c0be868b06a6256412a896502d60d0438d87a284ab25e44b48977030e0f14206845b10d206ec346417392e203a436d80d30dd225dc1b682c912ea05e4179848f06b625e44a9802904a613544b485150b0a0c3c21786dd000e00344b3839d12ca0dcc0cc816b0da21c6c367817312b2063c20483eb07be21a4156417392ca25e42c286d70da61e3c1a087d70d161e8a0b5c2bd12d1034e4b880e90dd225dc1b682c912ea05e417982fd05fe0c3436e8007001a259c06689530052062c042808300ea05cc1ac80d30986133426984d501ee2594059817d06a625642a586bd0a4a14d44b0896302760e9c02c804306de05ac378814882fb185430986a312d503de00387d712e21ba44ba80cd12ee0db4164817905e60c1c17e842f08ce056c0d1872701de1e6c4b0896d12f604ec01c83df153e1032069c17306b2254c014897112ee03a41b686e912ea0334164817905e60bfc0c5808500f601d4041830505fa0c3436e8007001a259c36a800901a605f405980f712b204fc1a981e903ce01644b5852701621c1c366806b0fb2006407e812512c614ec33287a9154a17aa07bc953005225c44bb80e906da1ba44ba80cd059205e417982ff0316021403a80830dba034c0be80b312ca05cc1ac807b00e2) ((.seq (ReplayFast.packedGroup 6 0x10e421d843d087e29045228a3b146e28bc03c80310a5216ec2a5867f0982131c25780b7030500c64b08131001a259c4b889bb131e26642558111022600e40188035020e25b44c187290e3626144d182cf144a262451589911442265450d899b142a267c50789a9141226c450189bf13fa271c4e789d713be279c4fa89ed0b1a186c30c407992ee05cc30b86150d3a1ef438681990de201e204ec00d12ce039c29a8199011312bc537404f92e20b244bb817300aa1ba4120830505fa10bc17f848f061a25d40bc86dd0db6014436986d50c2e18544a9802901960214041807100ea02244b4804f12b204fc0f381e9016206544b586cd01ee0d641a4834d0a4e05f451c8a3109820274059806b003203f407881c9024a25ec02c87b504ee067a078c97702e600344b3895512c6039c332853b0aea03c43da87b1065a0f4c4bd83df081a12141d7831c81ef25c4164897702e60154374824105fe00044a9802912ea032c0418089061a25a40278959027e079c058808500ea261c0388305085e1b7407b839b038506564b882c912ee05cc02a86e904820bfc0008953005225d4065808301120c344b4804f12b204fc0f380b1010a01d44c38071061e10bc36e80e906a6102407b8014809f034c2c1808912d2254c4b882c912ee05cc02a86e904820bfc4ba80cb0052021403a808305fa0c4418686dd0db6014400689670dae1b4c36a894d12ae03a4027835906960d1c5188a39013a259405985f903c22584568813b12f2079c0f480590e4e216431f80b1008a25b44bd85bf00d607240e6858d0036258c1238535021e157c2bd409d811225a4000895312e20b244bb817300aa1ba412082ff12ea032c014808500ea261c0388083085e119c1868007032202744b0840d03460f7c14b897b0e1a026e3668a68809f25c407480890002254c164897702e60154374824105fe25d40658029010a01d44c3807101060c3c217830d0dba1b6c028800d12ce013c07b85f912c902264a98971059225dc0b980550dd2090417f8975019600a4042807500e2020c217848f08ce05e436d805110be21944bd897907be1024206835906760efc1e2809b12b20d4c1a4896b0d9a02240b4c97912f61614003800d12ce2554001812d090212144b186510f62039c3ee83890d160c8422e833103ca06540ee409b8136034e124896a813700344b3897700a221944bc8971059205cc02a86e9048210bc42f897b07be10341e289650bee0efc204833b0b0a254c17f8975019600a4042807500e2020c188848f02f21b6c0748353068e09340968481090a258c32887b10a6a29c42608574809f160c4b4897702e600344b382ab080e25ec42c897915a2014c1e2896103ce0784027836280ab01444bb817312e20b2400689670c2e1a4c30a861300aa0d6455b835306960d1c07489590b06254c18f85f9013625d40bc80cb01a6100c0c5818712d2217c432897b12f204a426684d10982131c0b486e30422258c0c185b30d1e19443268a4704fa0e4414686cf0d7e1d7a0c1c96910be25ec43289790482123c4ba8179025a10dc18a82fd05fe254c0658959001a259c2fc858312e22554001894b129e15440c1808100e201d4563802f037e2b242e9868e8307217c4bd886512f204dc19c82850c2e185414f8183041204c44b789610d7e18ac3dc8564842317e432585350d1e16cc2a8416992e20b244bb817300aa0d6455b835306960d1c074831f0136034c2018953030e01440c5896910be21944bc8129099a25ec12082ff091e25d4065817912b200344b385f90052160c4aa80031296253c26f813300e201d40ea8963025a10dc0b48ac7005e25840df80a715921a3c107c5d30aa107562fc864b0a6a1a3c2d88550825325ec120831505fa0bfc247895312ea032c0bc8959001a259c2fc80290b0625c44aa80031296253c538854b0a6a14944b18961025a04c421b8169030602040944183826e0ce4142832312a600a44aa80031296253c045829f042202cc009805900c205ee0208ac682d310dc4ba80cb12aa000c4a5894f09be04cc094c07100ea2b1c0de802e81a725c4164897702e6026c1208311085e0bfc233830d12a625d4065805506b22adc1a98959001a259c18f85f90052160c074834700a2001c30b86930c2a184c042808300ea019c37187830dd610344bc83df07b225ec42f87b512d20b1c22485250a9613442608a6902b61a2c0598169033d026e02a897706b22adc1a98959001a259c18f85f912a600a42c1897101d201440b982c9001e1c84435885d0eca01344bc897b031603241ef8057010a020c03a80670f0610342128469082a2b4404d8961016614942a58551098214d40a48963008604d402c405792b2259c2fc81f7025e2b444b085250a96154426085350a7205244b18043072204d40e4812880ab01444bb817312e20b2430a861300ae017c02a80e912d61a941b88953098225640c7837d04821c7c3b2896d04e6052202bc05112ee05cc4b882c912a60c7c014805712d221ac42f886512ea09044bd897902f2032c24782ff085e0c3c1be839907be063c4b780e70822256434c89630f060efc1e1812d09be04cc227807100ea00bc1b8896b016f083c111402f887225d44aa80031296253c017832080af254c014805112ee05cc4b882c90192062c1be838102f6) (ReplayFast.packedGroup 6 0x25d40658977009e00a416480d301d20bb417f808300c600344b385fb00fe0d2c1a386db0dba02944bd811310ca00641fe808509ce1fc4093896301e6185434986f90d9e25e4185846706a60d642c18951129a17bc083868f0992133427c8abd0a961ccc307859101b21e742b381b902c5041e4bc89550006252c4a78951129a140c0dd858909ea117c0518ac681e7259c4b987f112f225d4176830d020e035e09a81248033044c4328979014a25ec0068967006a25cc4a9897101e21ba44ba80cb12ee013c01482c901a603a417682ff010a139c04182fd085e0c3444886dd0db601fc2fd88b7081a0f144b2834112c203cc4b18131024a006438d86cf12da298408b804512de1a640a4401992c625dc4328979078a259400689670bf60d04481897b1226013c4b882c901a603a44ba895301960bb4183848f0da60d2c51880d70daa0d1c51c8a3f146e28bc1a9895501aa04a4172812d026e113c225843b087a0cac01885290032036a094c00d12ce17ec0b2896312ca0d04457886512f2075c4458901006a25cc34986150df209f447c81290cea0d820b2c96512a2253433f83a1157904a64608615006a25cc34986f911d6230c4b08963026222a44528979121e223c4bb804f12e20b2406980e912ea254c06582ed05fa23bc1a9889b06b223cc01488e1001a259c2fd858311ba241c472800711fa245445988db0c2e233c46c88c90c26231c36b8951129a255c34785030c62186c55f87331176158405186c91142145c2608045097e12ec538854b14c21abc46b85390bae14a4468868b112e22b444988f510f104961ab812881e725c407886db12ee044c4328979006a25cc02782c90dd2034c074897512a6032c176842f081a0f144b2800d12ce17ec36e834112c20efc052897b00520bfc04284e7091e119c186807f068e0d2c1a983590b06039c325853505ba29c42a885f3099a1344260859d0d1e0d5c09d81f3039202ec2ba8169089603ca089c0a512f600344b3803512e6254c4b880f10dd225d40658977009e00a416480d301d20bb417f808509ce020c217830d0e0e1b7436d807f068e0d2c1a983590bf6160c00489510d2618544ab8113081a1fc409386f912c61b3c092872d06b60b3c15f8135039217bc0f9863902ae05340d486910b2a2584264860f0f32159a092c97512f60b9436789710592034c07480cb05da0c3c23380290b0600d400389550006252c4a7861512f209ac22d8463016204dc5638323066a028c036875f00261a6400d87d9044a1ae410b4113814a25ec4a9897101e21ba44ba80cb12ee013c01482c901a603a417682ff01060c3436e86db00fe0d4c1ac800d12ce17ec2c181130e3a1cb41ad82bf02c20554092853512c604d4094c1c903e5049600689670bf6160c36984ab14e2154426682d10a39044e052897b12e203c436e86db01a625dc03f835306b200344b385fb0b06001c36b86d30daa25e413583c512ca0d040e3828d01e603dc3d986990fae1e8c394871b02d503de2fd85830c9614d434384cd14e103ce052897b051a25c407886db12ee25e41e28965001a259c2fd86dd068225841df89530dd225d4065804f00520b2406980e905da0bfc041808506260c44233830d00fe0d1c1a58053027607cc22e81c9017611cc4b1824d01ce1eb401f820d04c502960068967006a25cc4a9897101e21ba44ba80cb12ee013c01482c901a603a417682ff010a139c18382fd085e1b7436d807f068e0d2c1ac85fb0b06001c4a8894d0d26185442f864f0fd617bc09386f912c61b3c3ac80fd12f203dc20680a5020e03cc4b240a590be25444a68aad070e0292083c97912ea0bb4233830d12aa000c09a805303de07cc22f835d03920ed419083f907e103f642f80ef01da135434840f7801a259c2fd858312a225341e2896502be03ce55f80f281e300d44b98953005225dc027800d12ce17ec4b880d301d2160c16486930c2a0c7c04e897501960bb417f842f010a020c2738067016f1bec3c187f1081901fe01a897312a600a44bb804f001a259c2fd897101a603a416489550006252c4a786930c2a184c05b86e90db61b74383897501960bb424782ff085e0c4c17e830f010a020c20384090442088c27380bd00360eb43f8833f00420d1400981270df20c8c03f820504320fcc4b1832100fa080c10b83f1022e010c1c88231012e02ec4b0826500d61d541ce847f12f2111c4328635050102de01a895312ee013c00689670bf625c406980e90b060b2418f809d12ea032c1be82ec813b25cc006896712e225444a686930c2a1c5c435851b07661a4455f84e50e7e1bf2027c0d3056e254a01ac977009e00d44ac818f12a5015605c8058806b013c4bb803512d2062c4a940518d321e9201ac04f12ee034c01a8403068e0d2c1a9835912e203a400689670bfe0b240b980550dd225d40bc86dd00a2217c432897b12f2254c065818b030e259409484cd09a2130426384af0e1a1bdc37a86f1024e258c0c1827d0a86291c32885ea806b013c4bb803512d2062c4a9403592e203a4027800d12ce17fc2c182c912ee05cc02a86e904820c3c183842f091e25d40bc86dd0db6014436b86d30012217c432897b12f20f7c2088165077e0f0c4b28a4d14620d0400589611492254c01480cb031e062c04e8963026208e4096844f0896))))) ((.seq (ReplayFast.packedGroup 6 0x25a401a897300de25dc0788735061a02dc4b180e705ba00344b38535061e0c4c21782ff0e5a1c7437580d301d2160c4a8894d0d261854309819112c2254c0148083010a019c03284e70dc61c1c02985f901ae1fc437c8113080e0d64025814d00a2143c32d84f480a325d44bd896301ce0b740068967001225444ab85e90b2a13c42aa8a670ebd012e4b480b712c6039c003800d03da079c0e584750096049410680cd00a2098a092c96712e6139c4aa80031296253c1c241138daa0f7451c896901d200040aa83fd03da009c0e58351130d035e00c896900de00044a9897701e225c4015872112ea1cd417f80290106013c4bd830d016e258c07382dd001a259c29a8313085e034c0748583000e1b54206840902aa0d641a381ed03ce28e40e681cb00960d444c3820d019a15d426287a4819b039c14687ad04c5014e0068967006a25cc00c896900de254c4bb80f112e200ac39089750e6a0bfc014808509ce020c027897b061a02dc4b18535085e00244a8895700a61fc403985eb0bda055c0a6865b0b2902de09a8a9080e725a44b381ed03d6073402bc3bb12c5014e4b4819112c2034c2c18977001a259c004895112ae1034204816102aa053c1a981ed03d607344b1853514e217cc260823f0b2900ae01a8973003225a4037804f12f625dc078897101a603a42c182c9001a259c4bc802b12ca17e402b897505da0c3417f842f15a2254c4b080290106021403384e700e61b6c02980d703c207b44b18359039a14d41d4809880e700d44b98977001a259c3498615016d015e0068967006a25cc00c896900de00ac4b285f912f225dc078897112a2253434986150dd21c8c38b89530052015c042808309ce019c37d86fd0f061fc439f840d09ea10942c68ad106d225842928ac880af25c438b87230dd200344b3803512e600644b4806f005625942fc8979009e25ec4bb80f112a225340fb841715a22584292805701321fc4153873f09ea0da42c68ac880af25944b481f715a22584292800f001a259c2fc80d30b0625dc1ac83530aa2015c29a807312c501be0648952805725c4164897701e200644b4804f12f625e403780d301d200ac052c2ed12e900ae4b886e904aa00aa037c1ad078a0c34233842f03da117c237840c805725dc4bc83c5006a25cc078800d12ce25c434986150dd2254c014802b03ee1094042840d09ce0b32015c9710dd20c7c006896712a600a438f896d001e0dc44bc801912d206b44bb83c5009e25ec07880d301d2160c16489550006252c4a78ad103da079c0f58961039604fc4b1852501ce14d42a88359073a0e04110822308d2105c0ff820b08be00ac041404f803225a44bb803512e603c4006896712e225444a687eb009e01fc375871d0e5a25d40668735061a0bfc05280f309ea19740838961032225942fc83690b1a17bc2df84e700de254a083c8590f320e5a079c9730fd61a4c30a84e50eb21be2052c971003225a401a8973001a259c3f5807f12ea03344bb80f1009e1cd4217830d0b06001c410881f014a2b44203896106b20d9c53481e7099606b41af856481e3034c15b8952809f25e400c896912e2034c074803512e625dc164800d12ce1fac027807f12ea0334176830d08ce0bfc21780a5080e10341a380f10bf2254c4b28029035a02140f681e708be19a423c80bb026a0ed40ce83f107ee076a078c0d312ee00d40278971059225cc00689670fd601fc0748975003225a406682ed085e25e4052840706b20c34568896105fe160c349861501e2254c01480850106139c03386fb0db60782078c0d312ee00d40278971059225cc00689670fd601fc0748975003225a406682ed085e25e4052840706a60d64233830d0b06001c0ad81ad14d2079c268813501b30d5453840a592ee00d4069804f12e20b244b9800d12ce1fac03f80e912ea00644b480cd05da0c3c21782ff061a0bc44aa80031296253c18d83c5077e25942fc80a50132254c01481430dba1c1c0298083004e088411181ed00360d1423c801307e60fc2052c977078a25944b48ad112c2149400689670bf225c418d80d30b060d641a981e10a9605bc4a9407f92e61ba439e82a6809f0adc4a94019916e25c406980e90b0600d44b988dd12ee241c16488e5000e23f448a800d12ce22cc46d8617119e1a4c46c86151192184c46386d7129a255c2fd804f11c2254c014807f06b20d4c1a5834711e6226c07886e90db61b7438388ef12ea24044458891119a032c176846705fe0bf404284e7111e0294489897b02262194487897903ae00641fe87f1120a049c37c88a912c61b3c17288e901e6230c06c88af12ca0d040b288a512c2041c45e85bb0b7e1a3c29485d30b1a163c32882cf112622642b088ab117e1ca445088d312da0ddc08b88f511aa220a083c6cf12f225ec36b86d512a225342818631157e1ccc22d845f0eae1b24345846b0f661f7206cc615006a25cc349800d12ce254c4b880f10dd225d40658977009e00a416480d301d20bb417f808509ce00643f886f90d9e01fc1fe811310ca25e4052897b0106123c233834706960d642c1806500c601b422f846303721a2c4b0810702ae0362083c97512f60b94003800d12ce1944326847f0ebe0a3434c87dc80db2554001894b129e04dc563832300da004a06cc03512e6254c4b880f10dd2) ((.seq (ReplayFast.packedGroup 6 0x13c4898891061e119c47788c3031e226c02988cd115e22e447088dd120e239400388fd122a22cc46d8617119e1a4c46c86151192184c46389550006252c4a788bb002e0204033888d1116000420187f108020f741eb88f10442088c48288ff08b6117c00d868b067a11b421e846b08de04dc47b88e911f222fc191832b065e0ccc009814b0406009c01188ab048a0ddc46a889711a6228c06f8342800325c401a897312a6005c0338019010200744b189790b0600344b385ff12ee00ac4b28029031603c4164804d01a603a44ba82ed05fa013c01f830f060e0bec188842f091e119c02980070006252c4a786170c2a002c1ac834b068e101422d845f0d1610e421d813706460c941998335066e0dfc01782330002087410b8011007a01a40578059026225841bd80a70c562a6412540018102063c014800d12ce17fc069858312aa000c000894b129e184c112801b0406004c1bb802512c229b40538550805f04dc191897505da0bf417d8955000600044a5894f05ba010c1c88a4703b22b1c03080af0026016410681210049002e4b8803512e6254c03389790b0600344b380190bfe25dc0158965031600fc0268975031e00a402980f101a603a4164800908220884111831b077e0f0c00d8341149a2584005806f149200c421e802e806325bc34c89790c2e184c096845d05ca1a2c1bb814912da12fc357402f8da628c44b280d312aa1b5c001894b129e10e4225843b087e29045228a3b146e28bc018852901b60cac07081370426004a00bc01d12c625e401a89730b0600344b380190bfe25dc015896512a6062c01f897101e20b2402680d301d225d4176830f05fa0bfc233802900a62554001894b129e1a4c30a808b09ce00bc20187f108020f7411082230df6116c22f80210db61b7419e813700fa0d0419180b912c2004c098801700b100be4b8800d12ce00d44b980190bfe25dc015896512a600a407882c90b06062c02680d301d225d417682ff011600744b1897905fa013c01f846700a6001c044835906960d1c202845b08be1a2c21b8439087604dc19b802f12de1a643ee828d00fa0b8c05d8a4680fb00d44b98583001a259c00c85ff12ee00ac4b28953031600fc09b8333064e25c401480f10592013406980e912ea0bb417f808b09ce0c3c02989550006252c4a7861300fa2b1c0088021060208941218202805f25d4176830f0626000c4a5861705ba010c1c8802f044a09a411d8234811325d4176830f085e123c4bb80030c2a10441108223077e0f0c010802f011202b4171812d08fa0e3c09b8335042d02b6010808912ce25cc273897505da123c001894f0c2a049403e8017015a086c180821705060e3c241408992ce25cc273897505da123c4a5894f03b2074c092807d002e02b41808283013e0b54096402f804225d4176848f05ba0e44105847d03b200ba029c9710d9a1c1c1b8401d92ee00d44b980f112e20b240068967003217fc2c189530316013406980e912ea0bb417e818f005200ac4b28951129a039c325853505be2584066858d003a18c4346868f0986133455e86bd0e361ef44b681170ae9007607380d312ee00d44b980f10032254c0c7800d12ce17fc29a808912e20b242c1818b009a03a44ba82ed061e00a401589650c96033402982230416009c11082df12c225e401f8311085e119c4aa80031296253c00e806f00361004009845b08be0c8c1ba8136803b25c40068967006a25cc00c85ff12ee03c4164858312a6062c02680d301d225d417682ff0052022c00e84e70fe2049a066c5f109da17ca037c97100ce25e40148977003200ac07880d301d20b244aa80031296253c1108223004e104419f801b04160c6c1df806b0026025c191824d06420dac22e401d92ee006401a897312a6063c00689670bfe14d40448583031601344ba802b12ca00fc07382dd0c9625e401480f112e20b2406980e905da0bf4027830f085e0bfc247808b09ce17cc02982210446009c208801d067e082c1df88a7005e0e4405d847c80a7160c1ac8a710aa213342ce868e803b25c401a8583001a259c00c85ff12ee25cc015896512a6062c325802901e20b2402680d301d225d417682ff0116139c29a85f300a61b6c480858f1156223c44489031176063c16f88a50112233401f80e705ba23a444c88c112f2075c48782fd009e244c448830f085e123c47788c3113622bc45c88e111ba241c472800711fa245445988db0c2e233c34988d90c2a232430988c711e20884111802708220cfc10583bf005e025c05d8a4709021ec4130844b00da23ec46b88f5003a080444988d110e500be4b3897309ce25d416e82ed091e2554001894f005e01f4242832707120c82029c00d12ce16344b9897112a2253434986150c261bf43678abd0d1e16842cf86e2809f01344ba800d12ce25c442f864f0fd60bc4346815f0c561b4438d86cf12c225b442b811701e900fe006896712f6217c32787eb052a057a015c18712a500664bb80f112e2034c0748583059200344b386d7129a255c00c8969009e25ec037802b0e421bac393897512da1cd418682ff06220bf405b896301ce14d402989650bf2254c014808300ce0ca44b0813b007229840f381e9008a00fc31f81b1039a15ec03585bf0c1e006c2af810f048d014e4b8802b0e4225d4027897b0032) (ReplayFast.packedGroup 6 0x145a019c02912e2096c3c1402f92e21c5c39186e912ee00d44b9800112b2005c00c8969031204fc4a98979004a009c00e80c9005200344b38951129a1a4c30a81f70206105c0f38ad101f210240db89610fe214ac37d8ac909ca2a02013c0c9035a0a4c1ce402592a625dc0008959003225a40c480c912e200d44b9801712f200444bd801d005204fc164800d12ce25444a686150c260adc1b682b112d629444ba86cd0e461c7c38b86a512da035426684c1098e008c27a858d004a00bc0f38027006307ec232845b01f22a9c34589610a5615a2017c95912d204fc0d981b712c22b2429581c303f600b60f480b7039a08544b14027803a25c44bb836d0f06137c4bc83c307fe00344b38953056225d43918951129a1c5c01a82b70c2618544b586cd0d4a1334260802309ea163438f896d14a200044ac801912d206240648973002e00444bd8029027e0b2434981e703ea07dc0fc81fb08ca122c046803701f6139c37e87650e761d044b78273004e00ac096845d090a258c3d8808e80572554001894b129e01b4563803300a9009e1c680eb08fa0734066402592f225644b48189078a1872011c97301461a9c272873f0a2d007600c896912a60324014800112b204fc4bb818912e200d44b9801712ca00744bc872112ea0ac439a830d085e0c140f3840702a603e200ec965003225a44a980c90002256409f8977031225c401a8973002e06b40f38425030a0db418f4019801a259c4b8858512a6006402d80c9019625d4374886b0766013434485f705ad00664bb800112b2254c0c780290b0a25c401a8973002e001c00689670da61b5400c89790e421c743968865057225d4167873505fe10bc182801d0bee0c7c04189650e0e0944016879512c204fc31a87990d1213543eb401d92ee00044ac8953031e00644bc82b912e200d44b980170e4225d439a842f080e0c1417f88650e5a1c7437580290b0a00344b3801d06fa020c36e8161057d0076432858512b200344b3896501a209444b086350f322a5c168401992a600d44b98977001a259c4b880190bee0c7c374836d0e0e002c4b5401992a625dc0008959031e25c401a8973002e00444bd82c90c2a184c00c801d004600564ba800b12d61b3438386a506fa130405282f304ee0b940a4400b92ee00044ac818f12e200d44b9801700520b2400680e9014a0df417f842f061e1b743838083010a02640c282210446005400d80210015008e2c289710dd2027200ec03512a600644bb800112b225c44b9801712ca0e74217801d12d61c1c18f401d806a254c00c8971059203a405286e9063d00662c2897712e20db4158831f013a25d200bc97706b20d4c4b58707156d00464bb8971006a25cc00689670fd601fc4ba82b105920bc413b82ed061e10bc17f8029000225640a18099030a1b743838083010a25ac1108027002a006c005c097024900064bb800d12ce160c00c85ff12a6062c4b4804d0002032c4ba400192ee006400689670bfe25c44a9818b00021bac432835a800300d44b98583001a259c00c85ff12ee00ac4b289530052062c07889710592013406980e912ea0bb417e804f007e0c0c24784670c2e18544bc801d12c600043188023010202c4005835906960d1c2028403002204b423182e505ba1a2c08c896f12c21a6436080a70ea500464aa80031296253c00b8ac701460b8c02080c0801725c401a897312a6008c033888b000202c400c808112ee00ac4b28631003a258c4bc8583001a259c2ff8029031603c4164804d01a603a44ba82ed05fa013c01f830f060610bc247846700a62554001894f0c2608840058011003610041ee83d709ca01ac034803d064a02ac103802508c60cf40628202804b11b423780c10505008e000801d12c625e401a89730b0600344b380190bfe25dc015896512a600a40c580f112e20b2402680d301d225d417682fd009e00fc21782ff091e119c34986151112022c2738011080a100c011812d08c60b9408c86fd12c21b6c36e8340804700644bb803512e603c44b882c9001a259c2ff858312a6062c02680d301d225d41768467091e10bc015896500520bf4027801d0002222417f808b09ce0044201834706960d64318896312f200fc0c780070dae1b4c30b861508a2005c011896f0d320094523827d051a1b3c35f87dd09861304347854b059e029c39487a2804b25944b989550006252c4a786930c2a0b9417186fd158e1b6c36e81bd06822582011c2dd0722291a00bc18b031e17fc4aa80031296253c32881d90d1e2b1c26681bd0a96029c4b04011911e25dc01a8973003200ac4b28631117a258c4548583001a259c2ff8953031600fc4bc81d7121e244c4b88891009a25d447788c3031e226c02988cd115e22e407888e111ba241c16488e5000e23f448a88b311b6185c467869311b218544648613118e1b5c4a8894d12ae23c400587f10802241437c86fb11fe1b3c17286db0dba23a41a085bf0b7622944b0858d0b1e14a408c8561157a22ac44988f508c62284347846b08de0b3c2e988f9117e1ca444c88d310f9002e4bb800d12ce185c30a8411089e04b417282dd04fa25bc24186990d821944261868e80030074454803512e6160c0068967003217fc4bb802b12ca254c0c5803f12f2075c487802901e225c4164804d01a603a44ba82ed05fa))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x137c26e864f0c9621a404182cf12f6258c243802304fa0a4200ac971005e1c144b9870912d6254c0058977057200a428d886b001e16140008007001a259c4b2801512f60f7c1e580310d22077c3258963026a07cc0d4896105161e6413c87d70fb60d64146828e8063254c005800112ee0ae401489710e0a25cc1ef83cb0e1225ac435800f0b0a001c3498613038218d431b8961091204ec37081f30636205c0e4840d01261f5c4b1842704f20d6403b401592e200bc38289730e1225ac4a9800b12ee0ae4014851b10d6003c2c28001000e00344b386930c26193c348861f0c6e122400a86e104fe205c3eb87db06b21e9c1ca8048805f254c0058977057200a428d886b001e16140008007001a259c4b886930c26297c372865301c62594033810d0d22020c0ef864b03ee105c4b18407026a0d640f982a90fad006601189628017254c014886b000200344b389710d26184c005870b0e1225dc4b580190bee17ec4b2831700222564370835300ce0aec041401992e2002c38289730e1225ac4bb897912a6146c4358585000200344b386d7001225444a686170d260064343868504ce193c32586510c9a21a4008802d92f6258c55f82a3004725ec175873712de082413a83910086123200cc97100161c144b9870912d625dc385897912a600a428d886b001e16140008007001a259c36b86d50c2e185400c897b00461dfc13f8179004e0d64562893d005a1a440ef864b0f121ecc24789350d8212fc4f8402d92e2002c384896b12ee003c4a9802912f21c2c38289730046000428d886b0efe009c1a98959000e00641ac826b0b0a1f5c4bd83df003a0f2c00689670dae1b4c0e0862b12c21e8c09d893303e61b1c0e484c701b1009e0bc896b04fe00040e7839513e20664012c4bf0291008e4a9897100161c2c4bb870512e600644bd83df003a1c244b580290b0a0004003800d0d26184c1758023081210341ac835306362b14370828d09be020c243847d05d21424082402392a625c4005870b12ee1c144b9801912f60f7c00e80090daa1fd40008029079625e428d886b001e161400689670d26184c249841701060214033807b0dc2007c34881df0c960a444b18135072207cc4b781b3036a1cdc4b08633059d007e33b8258803b25dc4bc8029000225c4349861312ca0c5c1e286e1081a019c12f401992e2002c38289730e1225ac38589530052146c435800f0b0a0004003800d12ce1b5c369864f0d220044316861b0c56258409d80150ede09fc0bc801906b22b0c534893d0f4e1ea449d87a312de258c499820900861b1c131803b04da016200cc96b04fe00041ca819902e100564a8894d0efe2acc549401192e21a4c309831701fe1b82005c621000325c41648977006a25cc0008959002e00644b4818912a6032400f8979002225ec011801512ea002c4b5870706fa009405280b704ee05fa00ac95312ee00044ac801912d206240648971006a25cc00b801f12f200444bd800d12ce007400a8599027e25444a686e90e461c5c06a802503ce07a456880b7036e07340e5896112c600b401b4025804600644b48953019225dc0008959031225c401a8973002e07dc21281428047007c4bc895312ee00044ac801912d206240648971006a25cc00b801112f6075c0068967003a00542cc88ad1122244c4878029116e04fc46288f1113a237448382c911ca001c47e89151166236c30b88cf0d26236430a88c90c26231c4a8894d056e0db415888cb12d6238c5288ab704aa23b44ba86cd115e1c8c38f87170d4a234c4b680d5099a1304263802309ea009447f80270c4e06cc45e88a312c200b40fd842501f2103c29587f1112a15942b589050df60a9c34587b70c1615542ac84e70b921cec3a088f511f62304454889f111a226446b88e910e100b60168968804f25e44ac8969027e00c40f3402592e2254c4bb82b112ea1c8c4a8894d0e2e00344b3803506da0adc309861512d61b3435284cd0982008c27a84c7156e29440008959003225a40c480c912e6005c00f8979002225ec00a801d07fe1e0c2d585a9004a06cc22789610aca15ac2aa87c712c61df405b8741091604b2012c01f002a00744b8897706da1e0c2d488bd0b56225426f888907fe240c18d890112a60ac44ba872312a2253438b800d12ce00d415b86130c2a25ac36686a5099a130401184f50002256400c8969031203244b9801712f2004406a871f11a6095445788ed156e294447188cb12f6075c2cc88ad1122244c4878029116e04fc46288f1113a237448382c911ca001c47e88b311b6185c467869311b2232446381e703ee0234273888f0dfa1bec39d87410b96171c46b896f11d222644608619004a229c4b185750aaa156c14687b7114a227c47c88f7110d00960e483910215007e00e801912d2254c06480290002256409f8977031225c401a8973002e1c844ba82b10e6a0c3417f830503020df40f38083010a03e407d86dd003d005600c896912a603244bb800112b206244b8803512e6005c16486150c2625e4008897b004a00544bb8971006a25cc0008959002e00644b48189027e254c4bc8025004e0324008897b003a00a4006896712a2253437487230e2e00bc0198407084a106c0f381e915a202dc07c81b7039a072c4b089630a562b242c6803789ea144c272873f096e) ((.seq (ReplayFast.packedGroup 6 0x259402486e50dc21f94030871305fe10bc17e81cf01060214206835906a6018c4ac806912f60f7c1f1897309ce1be409380330c8a01b43d287d7051a1e6440b87b30a3a1d344e282cf157a131c285406d92c625ec4ac86d70da612ac36a84d10d32152c4b7851d07221e643d987de806721942c286d3095600cc3eb8799102e14741d886908067256436984ab09aa134434880330a9501a64a98977057200a443289750b0a00344b3864f01de017c36682970e1901864b8801f0d26000430986e10fca1b944a9800b12ee0ae40148975000e00344b386170c2a05e44b9804f06b20d4c4ac8069010a139c52786f90fd61fc44bd840d05ba10544b780610d321b042ee828680d32564005801f06b225d40bc897312e21f944a98977057200a4003800d12ce185c3498615012a105c20687f100c2193c4bd82e505ba1be44b785db063101860bc88650b0a185c30a805f12f60b9416e896f0d321b043eb84c3102e1a4202fc9730b0a00344b389710c2e03cc17b80fc809f05e44b9897712a600a4000802b001a259c1ca8407082e0682024c965003e254c0058977057200a4432800112ea00ac2c2800d12ce25c436b800912a2185c30a80670912020c25684db09de13dc27e81f7025e0bfc53a869105de077c327864b12f6258c01282e505ba04d413e896f03e61a6436081a9008a25840958799104a159c48f87fe807f1f8c37040338c6a147200fc001001625d4015800d12ce254c01885f7003d00ae30b86150c26017c13f827704f601244b5401f803e254c005897512ee0ac40008621005225e44b886930c2600ac4b586cd0e0e25cc0cb82ff085e073c041835900ce05f437084cd0636103443483df155a25ea015c01f0016254c018897512ee0ac401489790b0a0004006896712e2185c34986150c2600cc4b9803f10be25ec012846705fe10bc17e81cf010602141ac835306960d1c03384e712b21b8418d840d0fe2049c37c8963009a013c33c8675005625b414586b10966258401d82cf0262016402ac74d00a7010c4b7402b92b225c4033802912f200344b382c5005625842928551138a174c26385c30aca055c0a0402b92f20ddc098845b08c602c4015404f92ce17bc2d085a507621a3a026c95909a21b2434c89c512da25bc292811712c100fe0198973003e002c4a9803112ea25dc158802912f216140008007001a259c4b886d70daa25444a686930c2a184c01a82ff085e073c041808506b20d4c03384e712b21b8407b831b081a1fc437c803f0fb201344bd828d0f661d5c3a6815f059e2afc28a8684809b193c3a7815e807f135426886850b66271201ac9750b0a000400689670c2e184c554802512da25ec36486b10c9e1324343403392a6002c4ba8977056200a44bc800112e21a4c309819705fe020c0428067006a1b8200fc0010c4225dc005897512e2185c309801f10be25ec01f896b0d9a1c1c4b983df006609ec4b680930d621f1c4ad403392a6002c4ba8977056200a44bc800112e21a4c3098033004a020c21783c6807f007c42f897b0cf61a040058953006225d44bb82b10002188401489790b0a00344b389710d26184c13f80330106021403386e1063600d44b984e7006e0d641a9834b068e2564012830d08ce10bc17e840d0fe2049c2f789630b4a04d40e489c503e6131c0d981b512c20a2c2b282c500561a2c231402592ea185c3098aa905de25b417282dd0d920094358401f801625d400086170c2a184c01f896b0d9a007c13b827b009325bc4b680930d6212fc4ad87b70d7d007e000862112e200fc4b5870712e61b340058953006225d44bb82b1005225e42c2800d12ce1a4c3098033032e020c042842f039e019c03d83590dc205f418d84cd081a21a41f5801f0d2100fe0058953006225d44bb82b10002188401489790b0a001c006896712e21a4c309827f0066020c04280670dc20c6c01a897309ce00dc1ac835312b200fc55482c508ce2a9c4b0862b0a4a15444e284cd09a21cac3eb85d302b6170a01fc9590b0a185c309896d01260a2c36486b10f3e2584264803b098e04ec0d989c50a5216cc088869103fa077c0f9403792ea00040e78395017a0bba01ac97112ee0c6c005897504fe254c01882b1000218844bc8585001a259c0cb807b085e073c206835906a60a5c43483eb12b21c342f784af0b4a2712019c953001625d44bb82b1005225e4000800d12ce252c4a786170c2607dc04a811d05fe2aa405282ef12da024c14582c305961b243cf89610d6204ec0d9803b03e6016408a8651017e066c091809f12c6078c07382dd03b500c64ba8977056200a44bc800112e2254430b86930c260c5c3708067010612b417f8aa912da005636486b080171614003800d12ce25c436986d5001e21ac4a98029001625dc15c80150bee17ec4b28959005e1c244b583530f2a1f5c3cc879b0f2e25844b6813900720944081841b023e020c54f8406805f25644bb8029000225c434986130dca038c033808305760d641a98ab6802b254c00589770a3621ac2c28001001a259c4b886170d26184c01787090e0a25ac4b980150d0e1a14086864f0c96194432688690dc2258c076880b00461c5200ac971005e1c144b9870912d6254c0058977057200a428d886b001e1614000800d12ce1a4c3098015151a1f8c31786e10d22) (ReplayFast.packedGroup 6 0x6f40bd846280db258c0c78959030e259400689670dae25344ab80a70112170c26385d30aba1f1c2a8406192f2161430b86130c5618c42d98961008a25b404986c90d621f1c26389c4808b0b141524015800200b44bc800b003e25d4015803510be25ec012830f05fa0bfc4a98977031e25640c389650c4200a400689670bfa16144b886170c26138c09980150986132426684d50cfe19e428880450e0e139c030896100de15344e285350b46258c2f786ed00da0522037c0d312a600a44ba802b001a259c1ac87bd0f8e01e41108223012608040108125017229840988069834a258a030c18f12b2061c4b2818b001a259c2fe85850dae25344ab80a705be1704024c9c50a6a16343e3855d12c501164bd8977001a259c36a800912e61c3408283df00d21fd42d185ee802b25c4005895312ee061c4b280290002007c016897912ea00ac01a885f12f6009417f813309ba138c17e818b031e188400689670bfa185c34986130092139c02286450c9619d4167805f12c61c543a6896f008601844b08131022e01644b6803b0029018600689670c96258c0c78959030e25940c580290bfa161414580a700ee045c2e084c7135e083a022c85f12b21614006896712a2253430b86930d1e186c315859f0b62017c4b085ef0be61bb429a871512c62afc09880a30a2e130402289c514c21f1c04940498016254c4bb818712ca25c426e8001005a25e400f8975005600d442f897b004a0bf4247818f12b2062c3108029001a259c2fe8585000e1b5c36986170d26185430989730e1a05e41ef86cd0f1e01a40ea80a70b62258c4b0868f025a04c4328864d059e10fc3c48715051a0e443ae87dd0d7e1a2c3d18045097e2984358403592a6002c4bb818f12b2061c4b2818b00021884014802d12ea00ac00f8979001a259c2fe8585000e25c436b86d30daa185c3498613006a119c24782fd06120124370831b00de25ec03084c9099a135428a816b000a017c38a807f0dda1d34377812712de258c1c887b30fb61a2c040867300fa02260c78959030e259405385210ba6170a040c2590d1901fe4a98977031e25640c3896503160004310897512f2001c36b86d30c2e184c4b9870d0f1e01a43eb826b056a029c3d182c50d6101864bd89590c42161400689670c2e1a4c342868704ce056431685a10b66192c32882cf00be25844b18715026201a438686ed0e9a1bbc030406980d22562037c9590b0a00344b386170c26193c343868d0992133426a836f0c5616cc4b085530a6a258c036c11713b9012601689790002002c00f800d12ce17f44a98977031625d40158035061e0c2417f848f031e25640c389650c4200a42c2800712e21b5400486170d261374099816b000a13cc024897b00be1c5403684d500fe25cc386810507be1e3c3fa87d900de0a34328878880ff00344b3800b0bfa000400f802d0c42254c4bb818f0316061c4b2897912ea00ac01a830912e200a417f8133061e01244bd86930b0a13740b58617000a017c38a806d09aa133426484e305fa256400386d70da61b5430984e70dda1d34093896f12c60e443d987db0d1601bc339807700fb25843d181170d6101de0c78959030e259405385210ba61702037c68d0b3e17ba036c00d12ce16144b884dd02d62564342868702b2167c2d8864b0ca225844b1813100c61c34034c78f095e2712031c96312ce139c376874d00c317b44b78a6d07222ad202fc97b12f21b5c004829a809300344b3858512e213740b5895901a6254c01486930c2a193c343868d099a0dbc2d889c506b21a74386819909ce1d3c3f586f880670b14553402d92f200344b3800b0bfa161400089710dae00244a8894d0c2e1a4c435851b12ee1884384870512d6254c4b98187031625942e6868504ce193c32586510c9a21a4016401f92a602444bb400b8b0a0004006896712e21a4c309800b12ea00ac00f886512a600a44bb82b9009200cc2fb85fb12ca25640178353039e0bbc027831b0dc2019c244808309fa0aea024c97712a600a400089750056001c4b886930c2625ac06986cd005e1c1c4b981790e260bfc21782fd039e020c1ac806701de1b844bd87e507be1032017c953000225c4349861314be00bc4b24033803e254c0058977057200a4432800112ea00ac2c28007001a259c4b886930c2600cc3f1862f0dc2137c041809505fe0bbc0bc8973149e0184024835300be193c325897b12c6009416e804d104605243cc8797098601144b0896d0d0a04ec530405f82f225cc52788650b0a017c348897b098613541444049801625d400f895312ee0ae4000802b005200cc4b886930c261f8c37084df01060bfc177817912e6293c52f8707014a105c11580950c5e21942c2800d12ce185c30a84070446116441187990f2e25844b680390092193c325897b12c60b74098896f00b21a6402286c080931a4426a804880c3002c4ba801f12a625dc15c8001005600a401989710d26184c3f186e109be020c17f82ef02f225cc5278a5f0e0e029420b822b012a18bc4328585001a259c30b861506b2101c111845910461e643e487970f6e25844b680390092193c0ba897a80931a4434684c30276052412e80588067007c2558953001625dc15c802910ca00044ba802b0b0a001c006896712e21b5c36986d512a2253434986150c26))))) ((.seq (ReplayFast.packedGroup 6 0x102010c00112f2002c4b4801512ee254c0c5862112e21c144b9870912d6003c00c836d0052001c00689670d26184c019827500820d641a989590b0617e43ec8965062e1ea40d686e112c6019c09a8087010500664b88977000225e40058969002a254c0c5862106da00a400689670d26184c011803d0106021403386e106360114015802712e61c14273803706b2005c4ac8583004225ec012830d08ce0c1c05b801903a100864b889790002002c4b4801512ee254c0c5802712e6011401580290c420db40068967007a021427380830e0a00dc00b89590b060d64383896b0d26184c03386e10636008c003861505e21fac37c8a4f0eaa0bbc186846705fa0c1c568801912c227142a8828b09a214d416287d712c6056c09a8043047a016401080b2804f0004022802b12e225dc349861312a6002c4b4818b002a25e4310836d005200f404180670dc20c6c0428023000e00344b3817900f601d401382ef006e0c34233842f06220c3c1ac8ad1081a258414b83e507be0fac1ec857f0e1a25ec02386cd06a604fc3ec80d303d21ea407286690bd5009e4bb800b12d2254c0c58001002a25c44bc862106da00a401e808500e201ec02281790d26184c04180670dc20c6c003800d12aa000c4a586d5129e002400787090e0a1dbc4b5802706b20d4c1a5834712b2160c3ec804912f60f7c14683cb0fea10340398493036a0b4a024c179005600cc3d487a70f5608244b181350086098c1368313038a0162022c97112ee00044bc800b12d200544a9818b0c420db401489750e121c144b58973008a09e413a828b006625844bd8ad107be0f2a022c00112f2002c4b4801512ee254c0c5862112e225d438289730e1225ac007802306da00a4003800d12ce01144bd83df07962b4405b896112c615fc073804106b20d4c3eb89590f3a14d44f7404592ee002c4b489530316000400a897112f218841b68029007a02144ba870512e601d403d870912d6020c033802300660824020835906a625d400786930002184c4b886e1001625a400389590b061f643eb87a90d16258c09a80450efe13344e285250a5216e44b080b315a206cc53b404580661ea44b180430f561e9c00689670e96212442082630bde09b42d380b300b101064a9802900020e540cc403d804625c44bb800112f2002c4b4801512a6062c310836d005207dc115826f05fe105c5688961051600f401582c515520be4382817912e500f6000828b12e20db44ba87090e0a25ac4b98279007a0d4c1558199006625ea01ec001051625ac13c857f001625a4003800d12ce2564292803b12f60aac05b835903a100ee4b58975001e00cc104819906b21f644e287a90f4e1eac26689630efe010c01ac74b04c500ce30b861512de1d0c0b6402392e225dc0008979001625a400a8953031618841b68029001a259c349861312ca0c5c018801d035a1b843828067091225cc04184d907be0fac0fb810512f6079c0f6813f026a19a402b8958803325e430b86130a4a14a44b081b3027600cc4b680930d921ac43cf803b0221002e0008007001a259c4b886d30daa1a4c30985850016016c011886512ee254c06480cb12ea0514007870912d60064016c5fb0bea25643448353003e1e5437088170fad0066000800b0046254c065814512e225d438289730e1225ac02d8865001e1dfc06489770b0a00344b38a750d0e18dc2c3864f0c96194443480188047002c011886b12ea032c4a940238016016c2c28001001a259c00a80230bee17d44a980110d11008e000800b002a25dc02d8585001a259c4b88951129a1a1c13386850c9e192c328864d12c6254c07180cb12ea14cc0078709002225cc3bf896b157e21a401140158192254a005c5850002001c006896712e225444a686930c26002c2fe801510ca25dc01a86450c9e192c328897b12c6254c0488187031e062c4b289590746297c3f1862f12ea1b84342802b00ce130c26684d5157a01dc4b08131008200f44b9870d02ee1e3c247802d0f4900f60008975005600a44b1897b001a185c349803d05de123c17f83090116018c13e87150ffa11fa020c5d30b46154a01ec751051100d64a9818703162594317868c805b0a343c4401f92a618bc31b8488802b00344b3800b0bfa161400089710c2e1a4c3098979003e00b44ba802b12a600a44bb8187031e25944ac80d3006a217c4bd802508ce10bc18882fd061e0054370831b00c2010426184c9099a135433c804512c201242a6853512c600f44ee404981a60004310800d12ce1ef40378068808b063c4ac818712ca062c00689670bfa161436b894d12ae029c16f80490b850106000800d12ce002c2fe802d12ea254c4bb818f030e259401a8979003e00ac42f897b004a119c349861312e20054370831b00c20c5418782fd062210bc247895901a6062c31080290b0a185c34786450c96194402f896300da2584098806f009a01e401e896d0d6212cc01d82cf00b2015438a403d826225e44aa80031296253c30b82c5008a0ddc01c811714c206f42318041007a0a0c21c843b015208dc00982330402093a03cc97b12ee25d44aa800312e61c340bc83df0f1204b4208838b071e10dc1a5821f06420a7419c828480df04c44bb802b12f22554001894b129e0d6434e87c70442104404981ff07ba0b14022837714c2) ((.seq (ReplayFast.packedGroup 6 0x25dc00c897505622384000802b11de23740058969031622dc06480291122241c00a88c511ce001c47e8915001a259c45988db0c2e233c34988d90c2a232430988c711622594013891312f600944798023002e226c4ac8583032202dc4518961114e258c3cc800301ce14d447b82dd113223a417782ff085e0c4c041808500ce0194273888b0dc2223c3f28813100e205447f840d117a242c48687f10096241437c814d02a222ac449802f0f4a0a343d688f911ae00140e68573117e228443d4005801a259c004895112ae01442f480050b2900be4b28977001625a44a9818b019200644ba82b100520004015802712f6004c05b896301ce0b7417782ff0106019400d897312e20084383896b004a0c4c00a80850046005c4ac8583085e1a4c30980670dc21f94206804b02a2224c0a688ab001a259c3f88905032225840018815121a201c4858813117a23fc273888f111623a429a88990f3223dc45388a3113623cc48988b1119a238447788dd116e224448388c511ce001c47e89151166236c30b88cf11b2185446488c709961b2434c87c10ace234c46b88fb0aae227c43b401392a625dc00c897505620004015801b12e6002c4b4818b019200a4006896707961fc40174003802a1e642bf801b12e625c4010870712d625dc013897b00460d1c1a5802512a600644ba82b1000200ac00e800b12d2062c0648029000e00344aa80031296253c3eb87df0d320a344b782dd05de123c17f8313010602141c98065024a004c05c80bb0646099423e823114b1008e010895312ee00644ba82b1000200ac00589690316032401481cf072a008c389813500630b740bf402592a625dc00c897505620004015801b12e6002c4b4818b0192185c30a8359039e009438987bd149e05d2013c001003225d4015801b12e625dc005896912a6062c0648029002a001c006896710b21fac0128359005e06444b08367004e079a017c95312ea0ac44b986930c2a07dc18680850e26139c52786f8804f001c4b8801b12e6005442c8025002e25642c183590f3229a426584d50c2e0bdc006896701e600840058969000225444a681ad035e06ac1b288250dbe1fe428584f4804b00844a98977003225d415880010056005400e800b12d2062c064802912e2073c1ca80230e262aa409d804f12c20c6c3cc83648043254c4bb801912ea0ac4000802b003625cc005896903160324014800d12ce25c434986130dca194c033808305fe105c389840d149e1fc41534019803625cc4a98977000225c438281450562006200dc977001625a44a9818b019200a400a8001000e25c4349861302e6006c4ba802b02f20bbc18682ff085e073c041808506b2019c37286e10fc61f944b2840d03220f7c14b896112f61c342bf87990135006e4bb81730002005400e800b12d2254c0c580c90052001c006896712e21a4c309800f10c60064384870512d609e400d89650fc61b84033808303ee121c1508417004225ec1ef80b70556258c1ac835301ce147c209895904120b9c23e85f9053201ec174402192ee002c4b48953031603240b9802912e21a4c0008613002a007400c870912d609e400d89650fc61b840338083012a003c003803300820d641a989590b0629a40b38ac2803b25b43cb8092803725c44bb817300321c2400a8863001e002c4b48953031603240148001000e006c4bd83df0796064405b896112c615fc3cc80e70fae0d64020401b92e225dc0b980190e1225ac007800b12d2254c0c580c900520054003803300820d641a989590b0629a456187990f2e1ea44b0896d12c604ec01c8191008607d402c4019802a218c0078977001625a44a9818b019200a4000800712e21a4c3098a5f0dca194c017896500ce160c04181f7082e0644203896106b2294a00ac00b12d20004003800d12ce25c434986150c2625dc00a8953005203240c5862106da00644ba886f006200ac3da801b12e603cc3f5801d06b2005c4ac85830212020c042806709ce1b8437c8a4f0e9e20d4177830d058e17e44b38951129a17bc2c685a10b4a13d44e280a109621334285401d800200644ba802b12e225dc310836d001625a44a9818b019200a44bc81cf072a2aa4011828b0276258200dc015000225dc005801910de1ed44ba802b12e218841b6896912a6062c064802912f2001c3498613032e0c3423382ff085e0c440e78ad1010602141ac896100ce01d42bf828b0dc21124162831b081a0a5c38686cd14d21a2c0ad845b016606d406e401992e225dc00080150c420db4005896912a6062c064802912f200344b3885d0e121c144bd896b12e60f7c1e5801d15a202dc4b089630afe0a2c073827900820d641a989590bf214940a3401592ee002c4b48001001a259c4b8801512a600a40c5862106da00640108975006200ac2fc8959027e006c4b98017039e0e54011c0b505b5006e0058969003200344b38001002a25dc4a9818b12f2008401885f912b204fc4ba802b12e218841b68029000e065c18682ff0622073c0c08ad103ce020c0428359002e0d4c4b081b500ce01d43868527051602cc03586cd0fae0b1400d868b0f3a091a010c01912e225dc0008979001625a400a8953031618841b68029001a259c384870512d625cc010897b07be0f2c00e8ad1016e17e44b0896312b20a2c073835304f2) (ReplayFast.packedGroup 6 0x344b3800112a600a44bb800312ea032c25184990952129c24f897b12d225e42c2864f000a17dc2fd896512b2001c00e800b00120d4c4b586cd10ce03bc398817d0f36046c4b084cd0272033c01c86890c720442004c00b001a259c0008977000625d42538969000a17ec4ac85f712ca17f424c897b0c9e161424f89790952128c4a980cb00520024344800f09aa094408080ee8013002c4bb8001000625d424f8979000e00740068967094e25a400285fb12b217dc4b285fd0b0a12644bd84a90946254c065802912e21a4c309801f0c6a1b844b088170272094443387df02021a643d48008801725dc000800312ea127c4bc8007003a00344b384a712d200142fd89590bee25942fe849912f6193c2c284a912a6032c158802912e21b4c36a86930c260d643ca800b0d121454288836f0912057437087070fca25cc007825108360404205811707d6258c3d480c30fee2152007c00d12ce25dc000800312ea12644bd84a712d2193c25485850d12132400285f70bf6034424f897912c21e642b2400b801a259c0008977000625d42538969000a17ec36a86d306b21e54366849f12f2001c00e89590bee25942fe8585093225ec25484a312a6032c01489710d26184c00f86350dc2258440b813904a21f6c08087a90f4e0026530805312c5001e0068967000225dc0018975094e25a400285fb12b217dc4b285fd093225ec3278585093e25e425484a312a6032c014800712c2002434484cd09aa002c077817d02020d4c128400b800225dc00189750952002424f897912e21bac24c897b129a1c74253896912a200344b3864f0b0a1a2455e87f910520dbc00389610e4e25b413d82c9000a17ec4ac85f712ca17f44a980cb056200a41ac87b704a2214418282e105e900260038961000625d44bb8001093e25e44b8872712da09ec0068967094e25a400285f7063e1c7416485fb12b225942fe8585093225ec4a980cb056200a440e80ed01e605e417a830504a20d6400b8abb0d9a1c32003c9770002000c4ba849f12f225c438e86eb001a259c24c897b094e25a43278585095225444a681070c6a2af43444005801a259c4bb8001000625d424c897b094e25a43278585093e25e425484a312a60ac44b886170d261a1c34684d50a2218bc07682d7034e1c743fb82f7102e1c54386810510ce1f6c3c787a9108203942f5400392ee0004006896712e21b4c36a86930c26003c436800312f6126424d8495092e25a44bc85850a361c844ea870912d600b44bb8001000625ec24c8971092a25e4390800f10da126c4b4851b0efe161424b8953001a259c36b86d50d26184c086868714e61b84325864d102e03b43ed87370565000e000886d12ee254c014800d12ce25c4019800312d21614327851b0d122ab42e285fd0bf6259416b89590dd20db43848705002225ac4b9863504ea0d4c4b08199045a0942001c033000221b400789770956254c014800d12ce25c436984a5094e128406489790e420074001827306da1c24382896b12e6082400480050016001c1ac83530f4a29a44ac87a90f4e1eac3cc85f90a82258c4b0851d0a9e04d40218039099a01643bf826d0069002e0198953019200044bb84a112f225c4390801d10da129c001836d0e121c144b98009000a25ac13984a5001e00a400689670da61b5428d85fb0efe25643a583530f2a04f4562400992d609cc4bb89530052017428f85830afe258c4ac896100860d4c01c819904520162002c005095625c4000886d12ee129c25089790e42000c38289730e1225ac1b68033003a09cc4a980c90326129400780290da61a4c309800706b20d4c3d28a690f521e644b18961026a010c01c8059012a09b411480830076019c01f851c800f25c4000886d12ee129c25089790e42000c38289730e120db4019801d04e6254c064819300521a4c30981990456109c1388083010a019c37087e50816001c3d487a70f560632003c971000221b44bb84a7094225e439080030e0a25cc0c9870912a600a4019836d003a09cc0cc84270d26184c064822b0106019c37087e508160fac3f18965045e126c252800f001a259c06387db12c2202409d81a910aa19a40f84005800225dc253800f10da25c425089790e422acc00689670b0a193c28d86910e3203b2001c00f12a61dec28c85e2800325c434986130002002c4b4801512ee254c01480c9031600644ba802b0562004c00187e30dc2019c04182ff0e2600144bd80b70061001600c8975003625cc4bb8953000200ac005896903160324158802912e21a4c309801500061f8c370806701060bfc3898a4f09ba00344b38951129a185c42c80f305ee1fac16084f50cba1fe442940038026006c4b9897100421c1c4b588cd12a6))))))))))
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
def cut : Nat := 0x102000000000008000000000100000000000000001000000000000000000000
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
((.up 2 [1, 6, 10]), 0x2a03402803),
((.up 2 [1, 6, 34]), 0x8a03402803),
((.up 2 [1, 10, 18]), 0x4a05402803),
((.up 2 [1, 10, 34]), 0x8a05402803),
((.up 2 [1, 18, 34]), 0x8a09402803),
((.up 3 [1, 11, 19]), 0x4e05c03803),
((.up 3 [1, 11, 35]), 0x8e05c03803),
((.up 3 [1, 19, 35]), 0x8e09c03803),
((.low 3 [4, 7, 11, 19, 35, 67]), 0x20c2182302602c03804007),
((.up 4 [3, 8, 36]), 0x9204404807),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 6 [8, 2, 14]), 0x3a04406805),
((.up 6 [8, 2, 22]), 0x5a04406805),
((.up 6 [8, 2, 38]), 0x9a04406805),
((.up 6 [8, 14, 22]), 0x5a0740880d),
((.up 6 [8, 14, 38]), 0x9a0740880d),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.up 7 [8, 3, 23]), 0x5e04407807),
((.up 7 [8, 3, 39]), 0x9e04407807)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 7 [8, 15, 23]), 0x5e07c0880f),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.up 8 [7, 6, 72]), 0x1220440780d),
((.up 8 [7, 16, 72]), 0x1220840880f),
((.up 8 [7, 24, 72]), 0x1220c40880f),
((.up 8 [6, 24, 72]), 0x1220c40880d),
((.up 8 [4, 24, 72]), 0x1220c408809),
((.up 8 [4, 40, 72]), 0x12214408809),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.up 8 [24, 40, 72]), 0x12214418811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2201401802002203806008),
((.cycle [8, 16, 72, 80]), 0x14224410811),
((.cycle [8, 24, 72, 88]), 0x16224418811),
((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 10 [12, 14, 2]), 0x3a0640a805),
((.up 10 [12, 14, 26]), 0x6a0740c815),
((.up 10 [12, 2, 26]), 0x6a0640a805),
((.up 10 [12, 26, 74]), 0x12a0d40c815),
((.low 10 [9, 14, 2, 26, 42, 74]), 0x4504a03403805409004),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 15, 3]), 0x3e0640b807),
((.up 11 [12, 15, 27]), 0x6e07c0c817),
((.up 11 [12, 15, 43]), 0xae07c0c817),
((.up 11 [12, 3, 27]), 0x6e0640b807),
((.up 11 [12, 3, 43]), 0xae0640b807),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [12, 27, 75]), 0x12e0dc0c817),
((.up 11 [12, 43, 75]), 0x12e15c0c817),
((.low 11 [9, 15, 3, 27, 43, 75]), 0x22c2582b03603c05c09006),
((.endpt 10 0), 0x8b903)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 12 [11, 10, 28]), 0x720640b815),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x4602c0380400640a008),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x4602c0380400640b008),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x4602c0380320580a008),
((.low 12 [11, 10, 16, 28, 44, 76]), 0x4602c0380400640b014),
((.low 12 [11, 10, 16, 4, 44, 76]), 0x4602c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 76]), 0x4601c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x2301601c0200320580a008),
((.cycle [12, 28, 44, 60]), 0xf21641c819),
((.endpt 11 2), 0x8c907),
((.endpt 11 7), 0x8c911),
((.up 13 [14, 15, 77]), 0x13607c0e81b),
((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [14, 45, 77]), 0x13616c0e81b),
((.up 13 [29, 45, 77]), 0x13616c1d81b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.cycle [13, 15, 77, 79]), 0x13e26c0f81b),
((.cycle [13, 29, 77, 93]), 0x17626c1d81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.endpt 12 0), 0x8d903),
((.endpt 12 9), 0x8d915),
((.endpt 12 10), 0x8d917),
((.up 14 [13, 10, 6]), 0x3a06c0a80d),
((.up 14 [13, 10, 30]), 0x7a0740d815),
((.up 14 [13, 10, 46]), 0xba0740d815),
((.up 14 [13, 30, 46]), 0xba0f40e81b),
((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
((.up 15 [13, 11, 7]), 0x3e06c0b80f),
((.up 15 [13, 11, 31]), 0x7e07c0d817),
((.up 15 [13, 11, 47]), 0xbe07c0d817),
((.up 15 [13, 31, 47]), 0xbe0fc0f81b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.endpt 14 11), 0x8f919),
((.up 16 [14, 12, 8]), 0x420740c811),
((.up 16 [14, 8, 32]), 0x820840e811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [12, 8, 48]), 0xc20840c811),
((.up 16 [8, 32, 48]), 0xc210410811),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 2]), 0x5a0a412805),
((.up 18 [20, 22, 82]), 0x14a0b414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [22, 26, 50]), 0xca0d416825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.low 18 [17, 20, 26, 2, 50, 82]), 0x2482903203405009411004),
((.low 18 [17, 20, 22, 2, 50, 82]), 0x2482903202c05009411004),
((.low 18 [17, 20, 22, 26, 2, 50]), 0x2481901a02c05009411004),
((.endpt 17 0), 0x92903),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 83]), 0x14e0dc14827),
((.up 19 [20, 51, 83]), 0x14e19c14827),
((.up 19 [23, 27, 3]), 0x6e0bc13807),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.low 19 [17, 23, 27, 3, 51, 83]), 0x24c2983303605c09c11006),
((.low 19 [20, 17, 23, 3, 51, 83]), 0x24c2983302e05009c11006),
((.endpt 18 0), 0x93903),
((.up 20 [18, 24, 84]), 0x1520c414825),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x2502a01c03005209812008),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x2501a01c03005209812008)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.endpt 19 7), 0x94911),
((.endpt 19 11), 0x94919),
((.up 21 [22, 23, 29]), 0x760bc1682b),
((.up 21 [22, 23, 85]), 0x1560bc1682b),
((.up 21 [22, 29, 85]), 0x1560ec1682b),
((.up 21 [22, 53, 85]), 0x1561ac1682b),
((.up 21 [23, 53, 85]), 0x1561ac1782b),
((.up 22 [21, 30, 54]), 0xda0f41682b),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 18, 30, 6, 54, 86]), 0x2582b03603c05a0a81200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.low 22 [21, 24, 18, 30, 54, 86]), 0x2582b03603c0600b415024),
((.cycle [22, 30, 54, 62]), 0xfa1b41e82d),
((.endpt 21 7), 0x96911),
((.endpt 21 11), 0x96919),
((.endpt 21 19), 0x96929),
((.up 23 [24, 19, 31]), 0x7e0c417827),
((.up 23 [21, 31, 7]), 0x7e0bc1580f),
((.up 23 [19, 31, 7]), 0x7e0bc1380f),
((.low 23 [21, 19, 31, 7, 55, 87]), 0x25c2b83703e05e0a81300e),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.cycle [23, 31, 55, 63]), 0xfe1bc1f82f),
((.endpt 22 11), 0x97919),
((.up 24 [23, 22, 8]), 0x620bc16811),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [23, 32, 8]), 0x820c417811),
((.up 24 [23, 8, 56]), 0xe20c417811),
((.up 24 [22, 20, 8]), 0x620b414811),
((.up 24 [22, 32, 8]), 0x820c416811),
((.up 24 [22, 8, 56]), 0xe20c416811),
((.up 24 [20, 32, 8]), 0x820c414811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 24 [20, 8, 56]), 0xe20c414811),
((.up 24 [32, 8, 56]), 0xe210418811),
((.up 25 [26, 27, 29]), 0x760dc1a833),
((.up 25 [26, 27, 57]), 0xe60dc1a833),
((.low 25 [26, 29, 17, 9, 57, 89]), 0x2642c83903a0680cc11012),
((.low 25 [26, 27, 29, 17, 9, 57]), 0x2641c81d0360680cc11012),
((.up 26 [25, 30, 10]), 0x7a0d419815),
((.up 26 [25, 10, 58]), 0xea0d419815),
((.up 26 [30, 18, 10]), 0x7a0d412815),
((.up 26 [30, 18, 58]), 0xea0f41a825),
((.up 26 [30, 10, 58]), 0xea0f41a815),
((.up 26 [30, 10, 90]), 0x16a0f41a815),
((.up 26 [30, 58, 90]), 0x16a1d41e835),
((.up 26 [18, 10, 58]), 0xea0d412815),
((.up 26 [18, 10, 90]), 0x16a0d412815),
((.up 26 [18, 58, 90]), 0x16a1d41a825),
((.up 26 [10, 58, 90]), 0x16a1d41a815),
((.low 26 [25, 28, 30, 18, 58, 90]), 0x2682d03a03c0700d419024),
((.cycle [26, 28, 58, 60]), 0xf21d41c835),
((.up 27 [25, 31, 11]), 0x7e0dc19817),
((.up 27 [31, 19, 11]), 0x7e0dc13817),
((.up 27 [31, 11, 59]), 0xee0fc1b817),
((.up 27 [31, 11, 91]), 0x16e0fc1b817),
((.up 27 [31, 59, 91]), 0x16e1dc1f837),
((.up 27 [19, 11, 59]), 0xee0dc13817),
((.up 27 [19, 59, 91]), 0x16e1dc1b827),
((.up 27 [11, 59, 91]), 0x16e1dc1b817),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.low 27 [28, 25, 31, 11, 59, 91]), 0x26c2d83b03e0700dc19016),
((.endpt 26 11), 0x9b919),
((.up 28 [27, 20, 12]), 0x720dc14819),
((.up 28 [27, 12, 60]), 0xf20e41b819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.up 28 [26, 32, 12]), 0x820e41a819),
((.up 28 [26, 32, 60]), 0xf21041c835),
((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [26, 12, 60]), 0xf20e41a819),
((.up 28 [32, 20, 60]), 0xf21041c829),
((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 60, 92]), 0x1721e420839),
((.up 28 [20, 12, 60]), 0xf20e414819),
((.up 28 [12, 60, 92]), 0x1721e41c819),
((.cycle [28, 32, 60, 64]), 0x1021e420839),
((.up 29 [30, 31, 13]), 0x7e0f41d81b),
((.up 29 [30, 21, 13]), 0x7a0ec1581b),
((.up 29 [30, 13, 61]), 0xf60f41d81b),
((.up 29 [31, 21, 13]), 0x7e0ec1581b),
((.up 29 [31, 13, 61]), 0xf60fc1d81b),
((.up 29 [21, 13, 61]), 0xf60ec1581b),
((.up 30 [29, 32, 26]), 0x820f41d835),
((.up 30 [29, 32, 62]), 0xfa1041e83b),
((.up 30 [29, 26, 22]), 0x7a0ec1a82d),
((.up 30 [29, 26, 62]), 0xfa0f41d835),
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
((.up 30 [22, 14, 62]), 0xfa0f41681d),
((.up 30 [22, 14, 94]), 0x17a0f41681d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.cycle [30, 32, 94, 96]), 0x1822f42083d),
((.up 31 [32, 27, 23]), 0x820fc1b82f),
((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [32, 15, 63]), 0xfe1041f81f),
((.up 31 [32, 63, 95]), 0x17e1fc2083f),
((.up 31 [29, 27, 23]), 0x7e0ec1b82f),
((.up 31 [29, 27, 63]), 0xfe0fc1d837),
((.up 31 [29, 23, 63]), 0xfe0fc1d82f),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f),
((.up 31 [27, 63, 95]), 0x17e1fc1f837),
((.up 31 [23, 15, 63]), 0xfe0fc1781f),
((.low 31 [29, 27, 23, 15, 63, 95]), 0x27c2f83f03f0740d81701e),
((.low 31 [32, 29, 27, 23, 15, 95]), 0x27c2f82003f0740d81701e),
((.cycle [31, 32, 95, 96]), 0x1822fc2083f),
((.endpt 30 0), 0x9f903),
((.endpt 30 12), 0x9f91b),
((.up 32 [31, 30, 96]), 0x1821041f83d),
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
((.endpt 31 21), 0xa092d),
((.up 34 [36, 38, 50]), 0xca13424845)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 34 [36, 38, 2]), 0x9a12422805),
((.low 34 [33, 38, 42, 50, 2, 98]), 0x5106206409811421004),
((.endpt 33 0), 0xa2903),
((.endpt 33 9), 0xa2915),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 51]), 0xce13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.up 35 [36, 51, 3]), 0xce12423807),
((.up 35 [39, 43, 3]), 0xae13c23807),
((.low 35 [33, 39, 43, 51, 3, 99]), 0x28c3183305609c11c21006),
((.endpt 34 0), 0xa3903),
((.endpt 34 10), 0xa3917),
((.up 36 [35, 34, 52]), 0xd212423845),
((.up 36 [35, 52, 100]), 0x1921a424847),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x2903202c05009211822008),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x2901a02c05009211822008),
((.endpt 35 7), 0xa4911),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.low 37 [39, 33, 45, 53, 5, 101]), 0x2943283505a09c12c2100a),
((.low 37 [38, 33, 45, 53, 5, 101]), 0x2943283505a09812c2100a),
((.endpt 36 12), 0xa591b),
((.up 38 [37, 34, 46]), 0xba13425845),
((.up 38 [37, 34, 54]), 0xda13425845),
((.up 38 [37, 34, 6]), 0x9a12c2280d),
((.up 38 [34, 46, 54]), 0xda17426845)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 38 [34, 46, 6]), 0xba1342280d),
((.up 38 [34, 54, 6]), 0xda1342280d),
((.up 38 [34, 54, 102]), 0x19a1b426845),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.low 38 [37, 40, 34, 46, 54, 102]), 0x2983303605c0a013425044),
((.low 38 [37, 40, 34, 46, 54, 6]), 0x2981b02e05009a1282200c),
((.endpt 37 11), 0xa6919),
((.endpt 37 31), 0xa6941),
((.up 39 [37, 35, 47]), 0xbe13c25847),
((.up 39 [37, 35, 55]), 0xde13c25847),
((.up 39 [37, 47, 55]), 0xde17c2784b),
((.up 39 [35, 47, 55]), 0xde17c27847),
((.up 39 [35, 47, 7]), 0xbe13c2380f),
((.up 39 [35, 47, 103]), 0x19e17c27847),
((.up 39 [35, 55, 103]), 0x19e1bc27847),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.low 39 [40, 37, 35, 47, 55, 7]), 0x29c1b82f05009e1282300e),
((.cycle [39, 47, 55, 63]), 0xfe1bc2f84f),
((.endpt 38 7), 0xa7911),
((.endpt 38 11), 0xa7919),
((.endpt 38 35), 0xa7949),
((.up 40 [39, 38, 8]), 0xa213c26811),
((.up 40 [39, 36, 8]), 0xa213c24811),
((.up 40 [39, 48, 8]), 0xc214427811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [38, 48, 8]), 0xc214426811),
((.up 40 [38, 56, 8]), 0xe214426811),
((.up 40 [36, 48, 8]), 0xc214424811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.up 40 [36, 56, 8]), 0xe214424811),
((.up 40 [48, 56, 8]), 0xe218428811),
((.low 41 [42, 45, 33, 57, 9, 105]), 0x548690720b414c21012),
((.low 41 [42, 43, 33, 57, 9, 105]), 0x548690720ac14c21012),
((.low 41 [42, 43, 45, 33, 9, 105]), 0x5486905a0ac14c21012),
((.endpt 40 0), 0xa9903),
((.endpt 40 12), 0xa991b),
((.up 43 [41, 35, 11]), 0xae14c23817),
((.up 43 [47, 35, 11]), 0xbe15c23817),
((.up 43 [47, 59, 11]), 0xee17c2b817),
((.up 43 [35, 59, 11]), 0xee15c23817),
((.up 43 [59, 11, 107]), 0x1ae1dc2b817),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 59, 107]), 0x2ac3583b05e0b015c29046),
((.low 43 [44, 41, 47, 35, 59, 11]), 0x2ac1d82f0580ae14823016),
((.endpt 42 11), 0xab919),
((.endpt 42 35), 0xab949),
((.endpt 42 38), 0xab94f),
((.up 44 [43, 48, 60]), 0xf21842c857),
((.up 44 [43, 48, 12]), 0xc21642b819),
((.up 44 [43, 36, 60]), 0xf21642b849),
((.up 44 [43, 36, 12]), 0xb215c24819),
((.up 44 [43, 60, 12]), 0xf21642b819),
((.up 44 [48, 60, 12]), 0xf21842c819),
((.up 44 [48, 60, 108]), 0x1b21e430859),
((.up 44 [48, 12, 108]), 0x1b21842c819),
((.up 44 [36, 60, 12]), 0xf216424819),
((.up 44 [60, 12, 108]), 0x1b21e42c819),
((.up 45 [46, 47, 13]), 0xbe1742d81b),
((.up 45 [46, 41, 13]), 0xba16c2981b),
((.up 45 [41, 61, 13]), 0xf616c2981b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.low 45 [46, 47, 41, 37, 61, 109]), 0x2b43683d05e0b816c2904a),
((.up 46 [45, 48, 62]), 0xfa1842e85b),
((.up 46 [48, 38, 62]), 0xfa1842e84d),
((.up 46 [48, 38, 14]), 0xc21742681d),
((.up 46 [48, 38, 110]), 0x1ba1842e84d),
((.up 46 [48, 62, 14]), 0xfa1842e81d),
((.up 46 [48, 62, 110]), 0x1ba1f43085d),
((.low 46 [45, 42, 38, 62, 14, 110]), 0x5706e07c0ba1682601c),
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
((.low 48 [46, 44, 40, 64, 16, 112]), 0x2c0380400610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x2c0380400610bc16028020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x2c0380400610bc17028020),
((.low 48 [47, 46, 44, 64, 16, 112]), 0x2c0380400610bc1702c020),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x2c0380400610bc1702c050),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x2c02003085e0b816028020),
((.endpt 47 2), 0xb0907),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.endpt 47 13), 0xb091d),
((.endpt 47 14), 0xb091f),
((.endpt 47 19), 0xb0929),
((.endpt 47 21), 0xb092d),
((.endpt 47 22), 0xb092f),
((.endpt 47 25), 0xb0935),
((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 42), 0xb0957),
((.endpt 47 44), 0xb095b),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [51, 53, 113]), 0x1c61ac33863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.up 49 [53, 57, 113]), 0x1c61cc35863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.endpt 48 0), 0xb1903),
((.endpt 48 9), 0xb1915),
((.endpt 48 10), 0xb1917),
((.endpt 48 12), 0xb191b),
((.endpt 48 17), 0xb1925),
((.endpt 48 18), 0xb1927),
((.endpt 48 24), 0xb1933),
((.endpt 48 30), 0xb193f),
((.endpt 48 33), 0xb1945),
((.endpt 48 34), 0xb1947),
((.endpt 48 36), 0xb194b),
((.endpt 48 40), 0xb1953),
((.up 50 [49, 52, 58]), 0xea1a432863),
((.up 50 [49, 54, 34]), 0xda19431845),
((.up 50 [49, 58, 34]), 0xea19431845)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 50 [49, 34, 18]), 0xca18c22825),
((.up 51 [49, 55, 35]), 0xde19c31847),
((.up 51 [49, 59, 35]), 0xee19c31847),
((.up 52 [51, 60, 36]), 0xf21a433849),
((.up 52 [51, 60, 20]), 0xf21a433829),
((.up 52 [50, 60, 36]), 0xf21a432849),
((.up 52 [50, 60, 20]), 0xf21a432829),
((.up 52 [56, 60, 36]), 0xf21c434849),
((.up 52 [56, 60, 20]), 0xf21c434829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [60, 36, 116]), 0x1d21e434849),
((.up 52 [60, 20, 116]), 0x1d21e434829),
((.up 52 [36, 20, 116]), 0x1d21a424829),
((.cycle [52, 56, 116, 120]), 0x3a438869),
((.up 53 [54, 49, 61]), 0xf61b435863),
((.up 53 [55, 49, 37]), 0xde1ac3184b),
((.up 53 [49, 61, 37]), 0xf61ac3184b),
((.up 53 [49, 37, 21]), 0xd618c2582b),
((.low 53 [54, 55, 61, 37, 21, 117]), 0x2d43a83d06e0d81ac2502a),
((.up 54 [53, 56, 38]), 0xe21b43584d),
((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [53, 62, 22]), 0xfa1b43582d),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [50, 62, 22]), 0xfa1b43282d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.low 54 [53, 56, 50, 38, 22, 118]), 0x2d83b03806d0d41902602c),
((.cycle [54, 56, 118, 120]), 0x3b43886d),
((.endpt 53 48), 0xb6963)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.up 55 [56, 53, 63]), 0xfe1c43786b),
((.up 55 [56, 63, 39]), 0xfe1c43784f),
((.up 55 [56, 63, 23]), 0xfe1c43782f),
((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [53, 63, 39]), 0xfe1bc3584f),
((.up 55 [53, 63, 23]), 0xfe1bc3582f),
((.up 55 [51, 63, 39]), 0xfe1bc3384f),
((.up 55 [51, 63, 23]), 0xfe1bc3382f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 39, 119]), 0x1de1fc3784f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.up 55 [39, 23, 119]), 0x1de1bc2782f),
((.low 55 [56, 53, 51, 39, 23, 119]), 0x2dc3b83806f0d41982702e),
((.cycle [55, 56, 119, 120]), 0x3bc3886f),
((.endpt 54 24), 0xb7933),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x2e02003886e0d81a028030),
((.endpt 55 7), 0xb8911),
((.endpt 55 11), 0xb8919),
((.endpt 55 19), 0xb8929),
((.endpt 55 31), 0xb8941),
((.endpt 55 35), 0xb8949),
((.endpt 55 47), 0xb8961),
((.up 57 [58, 59, 49]), 0xee1d439863),
((.up 57 [58, 61, 49]), 0xf61d439863),
((.up 57 [58, 49, 41]), 0xea1cc31853),
((.up 57 [58, 49, 25]), 0xea1cc31833),
((.up 57 [59, 61, 49]), 0xf61dc39863),
((.up 57 [61, 49, 41]), 0xf61cc31853),
((.up 57 [49, 41, 25]), 0xe618c29833),
((.low 57 [58, 59, 61, 41, 25, 121]), 0x2e43c83d0760e81cc29032),
((.cycle [57, 58, 59, 60]), 0xf21dc3a873),
((.up 58 [57, 60, 62]), 0xfa1e43a873)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [60, 62, 50]), 0xfa1e43a865),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 62, 122]), 0x1ea1f43c875),
((.up 58 [60, 50, 26]), 0xf21d432835),
((.up 58 [60, 26, 122]), 0x1ea1e43a835),
((.low 58 [57, 62, 50, 42, 26, 122]), 0x5d07a07c0ea1c832034),
((.cycle [58, 60, 62, 64]), 0x1021f43c875),
((.endpt 57 0), 0xba903),
((.endpt 57 18), 0xba927),
((.endpt 57 48), 0xba963),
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
((.up 59 [63, 43, 27]), 0xfe1dc2b837),
((.low 59 [57, 63, 51, 43, 27, 123]), 0x2ec3d83f0770e41982b036),
((.endpt 58 0), 0xbb903),
((.endpt 58 12), 0xbb91b),
((.endpt 58 30), 0xbb93f),
((.endpt 58 48), 0xbb963),
((.endpt 58 57), 0xbb975),
((.up 60 [59, 58, 52]), 0xf21dc3a869),
((.up 60 [59, 58, 44]), 0xf21dc3a859)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.up 60 [59, 58, 28]), 0xf21dc3a839),
((.up 60 [59, 52, 28]), 0xf21dc34839),
((.up 60 [58, 52, 28]), 0xf21d434839),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x5e0400790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x5e0400790ec1a02c038),
((.low 60 [59, 58, 52, 44, 28, 124]), 0x5e03c8760e81a02c038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x5e0400790ec1d02c038),
((.low 60 [59, 58, 64, 52, 28, 124]), 0x5e0400790ec1d034038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0x5e0400790ec1d034058),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x2f02003c8760e81a02c038),
((.endpt 59 7), 0xbc911),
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
((.up 61 [62, 63, 125]), 0x1f61fc3e87b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.up 61 [62, 53, 125]), 0x1f61f43d86b),
((.up 61 [62, 29, 125]), 0x1f61f43d83b),
((.up 61 [63, 53, 45]), 0xfe1ec3585b),
((.up 61 [63, 53, 125]), 0x1f61fc3d86b),
((.up 61 [63, 29, 125]), 0x1f61fc3d83b),
((.up 62 [61, 58, 54]), 0xfa1ec3a86d),
((.up 62 [61, 58, 46]), 0xfa1ec3a85d),
((.up 62 [61, 58, 30]), 0xfa1ec3a83d),
((.up 62 [61, 54, 30]), 0xfa1ec3683d),
((.up 62 [58, 54, 46]), 0xfa1d43685d),
((.up 62 [58, 54, 30]), 0xfa1d43683d),
((.up 62 [58, 46, 30]), 0xfa1d42e83d),
((.up 62 [58, 46, 126]), 0x1fa1f43a85d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x2f83f04007d0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x2f83f04007d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x2f83f04007d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x2f83f04007d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x2f83f04007d0f41d03605c),
((.endpt 61 31), 0xbe941),
((.endpt 61 47), 0xbe961),
((.endpt 61 59), 0xbe979),
((.up 63 [61, 59, 55]), 0xfe1ec3b86f),
((.up 63 [61, 59, 47]), 0xfe1ec3b85f),
((.up 63 [61, 59, 31]), 0xfe1ec3b83f),
((.up 63 [61, 55, 31]), 0xfe1ec3783f),
((.up 63 [61, 47, 31]), 0xfe1ec2f83f),
((.up 63 [59, 55, 31]), 0xfe1dc3783f),
((.up 63 [59, 47, 31]), 0xfe1dc2f83f),
((.up 63 [59, 31, 127]), 0x1fe1fc3b83f),
((.low 63 [61, 59, 55, 47, 31, 127]), 0x2fc3f83f87a0ec1b82f03e),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x2fc3f84007f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x2fc3f84007f0f41b82f03e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.low 63 [64, 61, 59, 47, 31, 127]), 0x2fc3f84007f0f41d82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0x2fc3f84007f0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x2fc3f84007f0f41d83705e),
((.endpt 62 11), 0xbf919),
((.endpt 62 19), 0xbf929),
((.endpt 62 31), 0xbf941),
((.endpt 62 38), 0xbf94f),
((.endpt 62 47), 0xbf961),
((.endpt 62 55), 0xbf971),
((.endpt 62 59), 0xbf979),
((.up 64 [63, 62, 60]), 0x1021fc3e879),
((.up 64 [63, 60, 56]), 0x1021fc3c871),
((.up 64 [63, 60, 48]), 0x1021fc3c861),
((.up 64 [63, 60, 32]), 0x1021fc3c841),
((.up 64 [63, 48, 32]), 0x1021fc30841),
((.up 64 [62, 60, 48]), 0x1021f43c861),
((.up 64 [62, 60, 32]), 0x1021f43c841),
((.up 64 [60, 56, 48]), 0x1021e438861),
((.up 64 [60, 56, 32]), 0x1021e438841),
((.up 64 [60, 48, 32]), 0x1021e430841),
((.up 64 [60, 48, 128]), 0x2022043c861),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 66 [65, 70, 74]), 0x12a23442883),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.up 70 [72, 78, 86]), 0x15a2744888d),
((.up 70 [72, 78, 102]), 0x19a2744888d),
((.up 70 [72, 86, 102]), 0x19a2b44888d),
((.low 70 [69, 66, 78, 86, 102, 6]), 0x3305609c11a2284200c),
((.up 71 [72, 79, 87]), 0x15e27c4888f),
((.up 71 [72, 79, 103]), 0x19e27c4888f),
((.up 71 [72, 87, 103]), 0x19e2bc4888f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 72 [71, 70, 8]), 0x12223c46811),
((.up 72 [71, 68, 8]), 0x12223c44811),
((.up 72 [71, 80, 8]), 0x14224447811),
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
((.up 74 [78, 90, 106]), 0x1aa2d44e895),
((.up 74 [90, 106, 10]), 0x1aa2d44a815),
((.low 74 [73, 76, 78, 66, 90, 10]), 0x5a09c12a24842014),
((.cycle [74, 90, 106, 122]), 0x1ea3545a895),
((.up 75 [79, 91, 107]), 0x1ae2dc4f897),
((.up 75 [91, 107, 11]), 0x1ae2dc4b817),
((.low 75 [76, 73, 79, 67, 107, 11]), 0x6b09e12e24843016),
((.low 75 [76, 73, 79, 67, 91, 11]), 0x5b09e12e24843016),
((.cycle [75, 91, 107, 123]), 0x1ee35c5b897),
((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 77 [79, 109, 13]), 0x1b627c4d81b),
((.up 77 [93, 109, 13]), 0x1b62ec4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 80, 74]), 0x1422744d895),
((.up 78 [77, 80, 110]), 0x1ba2844e89b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.up 78 [77, 74, 70]), 0x13a26c4a88d),
((.up 78 [77, 74, 94]), 0x17a2744d895),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 70, 110]), 0x1ba2744d88d),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.low 78 [80, 74, 70, 94, 110, 14]), 0x3705e0a013a2504601c),
((.up 79 [80, 77, 75]), 0x14227c4d897),
((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 71, 111]), 0x1be27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 72, 96]), 0x1822844f891),
((.up 80 [79, 72, 112]), 0x1c22844f891),
((.up 80 [78, 72, 96]), 0x1822844e891),
((.up 80 [78, 72, 112]), 0x1c22844e891),
((.up 80 [72, 96, 112]), 0x1c230450891),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x3905a0ac14a28842024),
((.low 82 [81, 84, 90, 66, 114, 18]), 0x3905a0a814a28842024),
((.low 82 [81, 84, 86, 66, 114, 18]), 0x390560a814a28842024),
((.cycle [82, 84, 90, 92]), 0x1722d4548a5),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [84, 87, 19]), 0x15e2a453827),
((.up 83 [84, 91, 19]), 0x16e2a453827),
((.up 83 [87, 91, 19]), 0x16e2bc53827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x398570a814e28843026)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.cycle [83, 84, 91, 92]), 0x1722dc548a7),
((.up 84 [83, 82, 68]), 0x15229c52889),
((.up 84 [83, 92, 116]), 0x1d22e4548a7),
((.up 84 [92, 68, 20]), 0x1722a444829),
((.up 84 [92, 116, 20]), 0x1d22e454829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 88, 68, 116, 20]), 0x3a0580a914c29044028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0x3a05c0b015229852028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.up 85 [86, 87, 21]), 0x15e2b45582b),
((.up 85 [86, 93, 21]), 0x1762b45582b),
((.up 85 [87, 93, 21]), 0x1762bc5582b),
((.low 85 [87, 81, 93, 69, 117, 21]), 0x3a85d0ae1562884502a),
((.low 85 [86, 81, 93, 69, 117, 21]), 0x3a85d0ac1562884502a),
((.low 85 [86, 87, 81, 93, 69, 117]), 0x3a85d0ae1582ac5108a),
((.up 86 [85, 94, 118]), 0x1da2f4568ab),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 70, 118, 22]), 0x3b0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 70, 22]), 0x2f0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 70, 118]), 0x3b05e0b015a2a85208c),
((.up 87 [85, 83, 95]), 0x17e2bc558a7),
((.up 87 [85, 83, 119]), 0x1de2bc558a7),
((.up 87 [85, 95, 119]), 0x1de2fc578ab),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e),
((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.cycle [87, 88, 95, 96]), 0x1822fc588af),
((.up 88 [87, 72, 120]), 0x2c457891)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.up 88 [86, 84, 72]), 0x1622b454891),
((.up 88 [86, 96, 72]), 0x1822c456891),
((.up 88 [86, 72, 120]), 0x2c456891),
((.up 88 [84, 96, 72]), 0x1822c454891),
((.up 88 [84, 72, 120]), 0x2c454891),
((.up 88 [96, 72, 120]), 0x30458891),
((.up 89 [90, 91, 93]), 0x1762dc5a8b3),
((.up 89 [90, 91, 25]), 0x16e2d459833),
((.up 89 [91, 93, 25]), 0x1762dc59833),
((.low 89 [91, 93, 81, 73, 121, 25]), 0x3c85d0b616628849032),
((.low 89 [90, 93, 81, 73, 121, 25]), 0x3c85d0b416628849032),
((.low 89 [90, 91, 93, 81, 73, 121]), 0x3c85d0b61682cc51092),
((.cycle [89, 90, 91, 92]), 0x1722dc5a8b3),
((.up 90 [89, 92, 74]), 0x1722d459895),
((.up 90 [89, 94, 82]), 0x17a2d4598a5),
((.up 90 [89, 94, 74]), 0x17a2d459895),
((.up 90 [89, 94, 122]), 0x1ea2f45a8b3),
((.up 90 [89, 82, 74]), 0x16a2cc52895),
((.up 90 [89, 82, 122]), 0x1ea2d4598a5),
((.up 90 [89, 122, 26]), 0x1ea2d459835),
((.up 90 [92, 94, 74]), 0x17a2e45a895),
((.up 90 [92, 82, 74]), 0x1722d452895),
((.up 90 [92, 74, 26]), 0x1722d44a835),
((.up 90 [92, 122, 26]), 0x1ea2e45a835),
((.up 90 [94, 82, 74]), 0x17a2d452895),
((.up 90 [94, 82, 122]), 0x1ea2f45a8a5),
((.up 90 [94, 74, 26]), 0x17a2d44a835),
((.up 90 [94, 122, 26]), 0x1ea2f45a835),
((.up 90 [82, 122, 26]), 0x1ea2d452835),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 94, 82, 74, 122, 26]), 0x3d05e0b51642904a034),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x3d05e0b816a2c84a034)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.cycle [90, 92, 94, 96]), 0x1822f45c8b5),
((.up 91 [92, 95, 123]), 0x1ee2fc5c8b7),
((.up 91 [92, 83, 75]), 0x1722dc53897),
((.up 91 [92, 83, 123]), 0x1ee2e45b8a7),
((.up 91 [92, 83, 27]), 0x1722dc53837),
((.up 91 [92, 75, 27]), 0x1722dc4b837),
((.up 91 [92, 123, 27]), 0x1ee2e45b837),
((.up 91 [89, 95, 83]), 0x17e2dc598a7),
((.up 91 [89, 95, 123]), 0x1ee2fc5b8b3),
((.up 91 [89, 83, 123]), 0x1ee2dc598a7),
((.up 91 [89, 123, 27]), 0x1ee2dc59837),
((.up 91 [95, 83, 75]), 0x17e2dc53897),
((.up 91 [95, 83, 123]), 0x1ee2fc5b8a7),
((.up 91 [95, 83, 27]), 0x17e2dc53837),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 91 [95, 123, 27]), 0x1ee2fc5b837),
((.up 91 [83, 75, 27]), 0x16e29c4b837),
((.up 91 [83, 123, 27]), 0x1ee2dc53837),
((.low 91 [89, 95, 83, 75, 123, 27]), 0x3d85f0b71642984b036),
((.low 91 [92, 95, 83, 75, 123, 27]), 0x3d85f0b816e2984b036),
((.low 91 [92, 89, 83, 75, 123, 27]), 0x3d85c0b71642984b036),
((.low 91 [92, 89, 95, 75, 123, 27]), 0x3d85f0b816e2c84b036),
((.low 91 [92, 89, 95, 83, 123, 27]), 0x3d85f0b816e2c853036),
((.low 91 [92, 89, 95, 83, 75, 27]), 0x2f85c0b71642984b036),
((.cycle [91, 92, 95, 96]), 0x1822fc5c8b7),
((.up 92 [91, 90, 96]), 0x1822e45b8b5),
((.up 92 [91, 90, 84]), 0x1722dc5a8a9),
((.up 92 [91, 96, 84]), 0x1822e45b8a9),
((.up 92 [91, 96, 28]), 0x1822e45b839),
((.up 92 [91, 84, 28]), 0x1722dc54839)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.up 92 [90, 96, 84]), 0x1822e45a8a9),
((.low 92 [90, 96, 84, 76, 124, 28]), 0xc01722d054038),
((.low 92 [91, 90, 84, 76, 124, 28]), 0xb916c2d054038),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [94, 89, 77]), 0x17a2ec5989b),
((.up 93 [94, 85, 77]), 0x17a2ec5589b),
((.up 93 [94, 77, 125]), 0x1f62f45d89b),
((.up 93 [95, 89, 77]), 0x17e2ec5989b),
((.up 93 [95, 85, 77]), 0x17e2ec5589b),
((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
((.up 93 [89, 85, 77]), 0x1762cc5589b),
((.up 93 [85, 77, 125]), 0x1f62ec5589b),
((.low 93 [94, 95, 89, 85, 125, 29]), 0x3e85f0bc1762c85503a),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb),
((.up 94 [93, 96, 30]), 0x1822f45d83d),
((.up 94 [93, 90, 86]), 0x17a2ec5a8ad),
((.up 94 [93, 90, 126]), 0x1fa2f45d8b5),
((.up 94 [93, 90, 30]), 0x17a2ec5a83d),
((.up 94 [93, 86, 126]), 0x1fa2f45d8ad),
((.up 94 [96, 90, 86]), 0x1822f45a8ad),
((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 126]), 0x1fa3045e8b5),
((.up 94 [96, 90, 30]), 0x1822f45a83d),
((.up 94 [96, 86, 78]), 0x1822f45689d),
((.up 94 [96, 86, 126]), 0x1fa3045e8ad),
((.up 94 [96, 78, 126]), 0x1fa3045e89d),
((.up 94 [96, 126, 30]), 0x1fa3045e83d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 86, 30]), 0x17a2d45683d),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.up 94 [86, 78, 126]), 0x1fa2f45689d),
((.low 94 [93, 96, 86, 78, 126, 30]), 0x3f0600bd1742b04e03c),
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
((.up 95 [96, 127, 31]), 0x1fe3045f83f),
((.up 95 [93, 91, 87]), 0x17e2ec5b8af),
((.up 95 [93, 91, 127]), 0x1fe2fc5d8b7),
((.up 95 [93, 91, 31]), 0x17e2ec5b83f),
((.up 95 [93, 87, 127]), 0x1fe2fc5d8af),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.up 95 [91, 87, 31]), 0x17e2dc5783f),
((.up 95 [91, 79, 31]), 0x17e2dc4f83f),
((.up 95 [91, 127, 31]), 0x1fe2fc5b83f),
((.up 95 [87, 79, 127]), 0x1fe2fc5789f),
((.up 95 [87, 127, 31]), 0x1fe2fc5783f),
((.low 95 [93, 91, 87, 79, 127, 31]), 0x3f85f8ba16c2b84f03e),
((.cycle [95, 96, 127, 128]), 0x2023fc608bf),
((.up 96 [95, 94, 80]), 0x1822fc5e8a1),
((.up 96 [95, 94, 128]), 0x2023045f8bd),
((.up 96 [95, 94, 32]), 0x1822fc5e841),
((.up 96 [95, 80, 128]), 0x2023045f8a1),
((.up 96 [95, 128, 32]), 0x2023045f841),
((.up 96 [94, 92, 32]), 0x1822f45c841),
((.up 96 [94, 80, 128]), 0x2023045e8a1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.up 96 [94, 128, 32]), 0x2023045e841),
((.up 96 [92, 128, 32]), 0x2023045c841),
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
((.up 100 [108, 116, 36]), 0x1d236464849),
((.up 100 [116, 68, 36]), 0x1d232444849),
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
((.low 102 [101, 104, 98, 110, 118, 70]), 0x3b06e0d019a3286208c),
((.up 103 [111, 119, 71]), 0x1de37c6788f),
((.up 103 [111, 119, 39]), 0x1de37c6784f),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 99, 111, 119, 71, 39]), 0x3b86f0d019e3184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.low 103 [104, 101, 99, 111, 119, 71]), 0x3b86f0d019e3286308e),
((.up 104 [103, 102, 72]), 0x1a233c66891),
((.up 104 [103, 112, 72]), 0x1c234467891),
((.up 104 [103, 120, 72]), 0x34467891),
((.up 104 [102, 100, 72]), 0x1a233464891),
((.up 104 [102, 112, 72]), 0x1c234466891),
((.up 104 [102, 120, 72]), 0x34466891),
((.up 104 [100, 112, 72]), 0x1c234464891),
((.up 104 [100, 120, 72]), 0x34464891),
((.up 104 [112, 120, 72]), 0x38468891),
((.up 105 [106, 107, 109]), 0x1b635c6a8d3),
((.up 106 [108, 110, 122]), 0x1ea3746c8d5),
((.up 106 [108, 110, 74]), 0x1ba3646a895),
((.up 106 [108, 122, 74]), 0x1ea3646a895),
((.low 106 [105, 110, 98, 122, 74, 42]), 0x7a0dc1aa34862094),
((.low 106 [105, 108, 98, 122, 74, 42]), 0x7a0d81aa34862094),
((.low 106 [105, 108, 110, 98, 74, 42]), 0x6e0d81aa34862094),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x7a0dc1b0354690c4),
((.cycle [106, 108, 110, 112]), 0x1c23746c8d5),
((.cycle [106, 110, 122, 126]), 0x1fa3d46e8d5),
((.up 107 [108, 111, 123]), 0x1ee37c6c8d7),
((.up 107 [108, 111, 75]), 0x1be3646b897),
((.up 107 [108, 111, 43]), 0x1be3646b857),
((.up 107 [108, 123, 75]), 0x1ee3646b897),
((.up 107 [108, 123, 43]), 0x1ee3646b857),
((.up 107 [108, 75, 43]), 0x1b235c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.low 107 [108, 105, 111, 99, 123, 75]), 0x3d86f0d81ae34863096),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x1c23646b8d5),
((.up 108 [107, 106, 100]), 0x1b235c6a8c9),
((.up 108 [106, 112, 100]), 0x1c23646a8c9),
((.up 108 [106, 112, 44]), 0x1c23646a859),
((.low 108 [107, 112, 100, 124, 76, 44]), 0xe01b235864058),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [110, 125, 77]), 0x1f63746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.low 109 [110, 111, 105, 101, 125, 45]), 0x3e86f0dc1b63486505a),
((.up 110 [109, 112, 106]), 0x1c23746d8d5),
((.up 110 [109, 112, 126]), 0x1fa3846e8db),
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
((.up 111 [112, 107, 79]), 0x1c237c6b89f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.up 111 [112, 107, 47]), 0x1c237c6b85f),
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
((.up 111 [107, 103, 79]), 0x1be35c6789f),
((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.low 111 [112, 107, 103, 127, 79, 47]), 0x3f8700df1ac3384f05e),
((.low 111 [112, 109, 103, 127, 79, 47]), 0x3f8700df1b43384f05e),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x3f8700df1b43584f05e),
((.low 111 [112, 109, 107, 103, 127, 47]), 0x3f8700df1b43586705e),
((.up 112 [111, 110, 128]), 0x2023846f8dd),
((.up 112 [111, 110, 80]), 0x1c237c6e8a1),
((.up 112 [111, 110, 48]), 0x1c237c6e861),
((.up 112 [111, 108, 128]), 0x2023846f8d9),
((.up 112 [111, 108, 80]), 0x1c237c6c8a1),
((.up 112 [111, 108, 48]), 0x1c237c6c861),
((.up 112 [110, 104, 48]), 0x1c237468861),
((.up 112 [110, 128, 80]), 0x2023846e8a1),
((.up 112 [110, 128, 48]), 0x2023846e861),
((.up 112 [110, 80, 48]), 0x1c237450861),
((.up 112 [108, 128, 80]), 0x2023846c8a1),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x400708dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x400708de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x400708de1b834050060)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.low 112 [111, 110, 108, 128, 80, 48]), 0x400708de1b836050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x400708de1b836068060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x400708de1b8360680a0),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 116 [120, 100, 84]), 0x3a4648a9),
((.up 116 [120, 100, 52]), 0x3a464869),
((.up 116 [120, 84, 52]), 0x3a454869),
((.low 116 [115, 114, 124, 100, 84, 52]), 0x748e61c832054068),
((.up 118 [120, 126, 102]), 0x3f4768cd),
((.up 118 [120, 126, 86]), 0x3f4768ad),
((.up 118 [120, 126, 54]), 0x3f47686d),
((.up 118 [120, 102, 86]), 0x3b4668ad),
((.up 118 [120, 102, 54]), 0x3b46686d),
((.up 118 [120, 86, 54]), 0x3b45686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0x3f0768ea1c83305606c),
((.cycle [118, 120, 126, 128]), 0x4047e8ed),
((.up 119 [120, 127, 103]), 0x3fc778cf),
((.up 119 [120, 127, 87]), 0x3fc778af),
((.up 119 [120, 127, 55]), 0x3fc7786f),
((.up 119 [120, 103, 87]), 0x3bc678af),
((.up 119 [120, 103, 55]), 0x3bc6786f),
((.up 119 [120, 87, 55]), 0x3bc5786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x3f8778ea1cc3385706e),
((.cycle [119, 120, 127, 128]), 0x4047f8ef),
((.up 120 [119, 118, 116]), 0x3bc768e9),
((.up 120 [119, 118, 128]), 0x404778ed),
((.up 120 [119, 118, 56]), 0x3bc76871),
((.up 120 [119, 116, 128]), 0x404778e9),
((.up 120 [119, 116, 56]), 0x3bc74871)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.up 120 [119, 128, 104]), 0x404778d1),
((.up 120 [119, 128, 56]), 0x40477871),
((.up 120 [119, 104, 56]), 0x3bc68871),
((.up 120 [118, 116, 128]), 0x404768e9),
((.up 120 [118, 116, 104]), 0x3b4748d1),
((.up 120 [118, 116, 56]), 0x3b474871),
((.up 120 [118, 128, 88]), 0x404768b1),
((.up 120 [118, 128, 56]), 0x40476871),
((.up 120 [116, 128, 104]), 0x404748d1),
((.up 120 [116, 128, 56]), 0x40474871),
((.up 120 [128, 104, 56]), 0x40468871),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x800ec1d034058070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x800ee1d034058070),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x800ee1d834058070),
((.low 120 [119, 118, 116, 104, 88, 56]), 0x770ec1d034058070),
((.low 120 [119, 118, 116, 128, 88, 56]), 0x800ee1d83a058070),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x800ee1d83a0680b0),
((.up 122 [126, 106, 90]), 0x1fa3d46a8b5),
((.up 122 [126, 106, 58]), 0x1fa3d46a875),
((.up 122 [106, 90, 58]), 0x1ea3545a875),
((.low 122 [121, 124, 126, 114, 90, 58]), 0x7e0f51e43905a074),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7),
((.up 123 [127, 107, 59]), 0x1fe3dc6b877),
((.up 123 [127, 91, 59]), 0x1fe3dc5b877),
((.up 123 [107, 91, 59]), 0x1ee35c5b877),
((.low 123 [124, 121, 127, 115, 91, 59]), 0x7f0f71e43985b076),
((.low 123 [124, 121, 127, 115, 107, 59]), 0x7f0f71e43986b076),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [126, 127, 61]), 0x1fe3f47d87b),
((.up 125 [126, 109, 61]), 0x1fa3ec6d87b),
((.low 125 [127, 121, 117, 109, 93, 61]), 0x3f87d8f21d43685d07a)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.low 125 [126, 121, 117, 109, 93, 61]), 0x3f07d8f21d43685d07a),
((.low 125 [126, 127, 121, 117, 93, 61]), 0x3f87e0fb1e43a85d07a),
((.low 125 [126, 127, 121, 117, 109, 61]), 0x3f87e0fb1e43a86d07a),
((.up 126 [125, 128, 122]), 0x2023f47d8f5),
((.up 126 [125, 122, 118]), 0x1fa3ec7a8ed),
((.up 126 [125, 122, 94]), 0x1fa3ec7a8bd),
((.up 126 [125, 118, 110]), 0x1fa3ec768dd),
((.up 126 [125, 118, 94]), 0x1fa3ec768bd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [128, 122, 94]), 0x2023f47a8bd),
((.up 126 [128, 122, 62]), 0x2023f47a87d),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 118, 62]), 0x1fa3d47687d),
((.up 126 [122, 94, 62]), 0x1fa3d45e87d),
((.up 126 [118, 110, 94]), 0x1fa3b46e8bd),
((.up 126 [118, 110, 62]), 0x1fa3b46e87d),
((.up 126 [110, 94, 62]), 0x1fa3745e87d),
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
((.up 127 [125, 119, 111]), 0x1fe3ec778df),
((.up 127 [125, 111, 95]), 0x1fe3ec6f8bf)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.up 127 [123, 119, 111]), 0x1fe3dc778df),
((.up 127 [123, 119, 95]), 0x1fe3dc778bf),
((.up 127 [123, 119, 63]), 0x1fe3dc7787f),
((.up 127 [123, 95, 63]), 0x1fe3dc5f87f),
((.up 127 [119, 111, 95]), 0x1fe3bc6f8bf),
((.up 127 [119, 111, 63]), 0x1fe3bc6f87f),
((.up 127 [111, 95, 63]), 0x1fe37c5f87f),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.low 127 [128, 125, 123, 119, 111, 95]), 0x4007f8fa1ec3b86f0be),
((.up 128 [127, 126, 120]), 0x4047f8fd),
((.up 128 [127, 126, 96]), 0x2023fc7e8c1),
((.up 128 [127, 120, 112]), 0x4047f8e1),
((.up 128 [127, 120, 96]), 0x4047f8c1),
((.up 128 [127, 112, 96]), 0x2023fc708c1),
((.up 128 [126, 120, 112]), 0x4047e8e1),
((.up 128 [126, 120, 96]), 0x4047e8c1),
((.up 128 [126, 120, 64]), 0x4047e881),
((.up 128 [126, 112, 96]), 0x2023f4708c1),
((.up 128 [120, 112, 96]), 0x404708c1),
((.up 128 [120, 112, 64]), 0x40470881),
((.low 128 [127, 126, 124, 112, 96, 64]), 0x808fe1f838060080),
((.extra 9 [10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c690cc196),
((.extra 20 [9, 10, 11, 17, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d41a6348660cb194),
((.extra 24 [9, 10, 11, 17, 18, 19, 20, 21, 22, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1ae3586a8d41a6348660cb194),
((.extra 30 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 35 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 37 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 38 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 45 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.extra 51 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 54 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 57 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f03dc7b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 63 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62]), 0x7f8fe1fa3f07d8fa1f03dc7b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.dbl 9 0), 0xca814),
((.dbl 9 1), 0xca894),
((.dbl 10 0), 0xcb816),
((.dbl 10 1), 0xcb896),
((.dbl 11 1), 0x199),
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
((.dbl 26 0), 0xdb836),
((.dbl 26 1), 0xdb8b6),
((.dbl 27 0), 0xdc838),
((.dbl 27 1), 0xdc8b8),
((.dbl 29 0), 0xde83c),
((.dbl 29 1), 0xde8bc),
((.dbl 30 0), 0xdf83e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.dbl 30 1), 0xdf8be),
((.dbl 31 0), 0xe0840),
((.dbl 31 1), 0xe08c0),
((.dbl 33 1), 0xe28c4),
((.dbl 34 1), 0xe38c6),
((.dbl 35 0), 0xe4848),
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
((.dbl 47 0), 0xf0860),
((.dbl 47 1), 0xf08e0),
((.dbl 51 0), 0xf4868),
((.dbl 51 1), 0xf48e8),
((.dbl 53 0), 0xf686c),
((.dbl 53 1), 0xf68ec),
((.dbl 54 0), 0xf786e),
((.dbl 54 1), 0xf78ee),
((.dbl 55 0), 0xf8870),
((.dbl 57 0), 0xfa874)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.dbl 57 1), 0xfa8f4),
((.dbl 58 0), 0xfb876),
((.dbl 58 1), 0xfb8f6),
((.dbl 59 1), 0x1f9),
((.dbl 60 0), 0xfd87a),
((.dbl 60 1), 0xfd8fa),
((.dbl 61 0), 0xfe87c),
((.dbl 61 1), 0xfe8fc),
((.dbl 62 0), 0xff87e),
((.dbl 62 1), 0xff8fe),
((.dbl 63 0), 0x100880),
((.dbl 63 1), 0x100900),
((.nth 10 31 55), 0xc112e1c420817),
((.nth 18 35 55), 0xc914e1c424827),
((.nth 19 31 46), 0x6f8c115217c20829),
((.nth 20 31 60), 0x7d8c11561ec2082b),
((.nth 25 31 42), 0x6b8c116a15c20835),
((.nth 25 31 47), 0x708c116a18420835),
((.nth 25 31 55), 0xc116a1c420835),
((.nth 25 31 60), 0x7d8c116a1ec20835),
((.nth 26 31 47), 0x708c116e18420837),
((.nth 26 42 47), 0x708d716e1842b837),
((.nth 29 31 55), 0xc117a1c42083d),
((.nth 30 31 55), 0xc117e1c42083f),
((.nth 31 35 55), 0xc91821c424841),
((.nth 31 37 47), 0x708cd18218426841),
((.nth 31 38 47), 0x708cf18218427841),
((.nth 31 42 55), 0xd71821c42b841),
((.nth 31 46 55), 0xdf1821c42f841),
((.nth 31 47 53), 0x768e11821b430841),
((.nth 31 47 54), 0x778e11821bc30841),
((.nth 31 47 55), 0xe11821c430841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.nth 31 55 58), 0xf71821dc38841),
((.nth 31 55 60), 0xfb1821ec38841),
((.nth 35 55 62), 0xff1921fc38849),
((.nth 37 38 55), 0xcf19a1c42784d),
((.nth 38 53 55), 0xed19e1c43684f),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 11 0 32 1), 0x18),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x2a03c028),
((.pair 21 0 31 0), 0x1802b02002c),
((.pair 21 0 32 1), 0x5602c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036),
((.pair 31 0 32 1), 0x60040),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 41 0), 0xd4),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 59 0), 0x78),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 35 0 59 0), 0x3203c048),
((.pair 37 0 41 0), 0x3506604c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows38 : List C6Projection.Row := [((.pair 37 0 61 0), 0x1f83303e04c),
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
((.stayc true 7 3), 0x2dd5a7),
((.stayc true 7 4), 0x2de5a9),
((.incc true 7 4 14), 0x16f2d3a1f),
((.stayc true 7 5), 0x2df5ab),
((.incc true 7 5 14), 0x16fad4a1f),
((.incc true 7 6 14), 0x1702d5a1f),
((.hole 16), 0x88851022),
((.incc true 8 4 16), 0x1742dda23),
((.incc true 8 5 16), 0x174adea23)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows38OK : C6Projection.checkRows cut rows38 = true := by decide +kernel
private def rows39 : List C6Projection.Row := [((.incc true 8 6 16), 0x1752dfa23),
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
((.stayc true 15 7), 0x33164f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows39OK : C6Projection.checkRows cut rows39 = true := by decide +kernel
private def rows40 : List C6Projection.Row := [((.stayc true 16 5), 0x33965f),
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
((.hole 44), 0x9686d05a),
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
((.incc true 25 9 50), 0x1cbb8ca67)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows40OK : C6Projection.checkRows cut rows40 = true := by decide +kernel
private def rows41 : List C6Projection.Row := [((.hole 52), 0x9a87506a),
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
private theorem rows41OK : C6Projection.checkRows cut rows41 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ rows6) ++ (rows7 ++ (rows8 ++ rows9)))) ++ (((rows10 ++ rows11) ++ (rows12 ++ (rows13 ++ rows14))) ++ ((rows15 ++ (rows16 ++ rows17)) ++ (rows18 ++ (rows19 ++ rows20))))) ++ ((((rows21 ++ rows22) ++ (rows23 ++ (rows24 ++ rows25))) ++ ((rows26 ++ rows27) ++ (rows28 ++ (rows29 ++ rows30)))) ++ (((rows31 ++ rows32) ++ (rows33 ++ (rows34 ++ rows35))) ++ ((rows36 ++ (rows37 ++ rows38)) ++ (rows39 ++ (rows40 ++ rows41))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ rows6) ++ (rows7 ++ (rows8 ++ rows9)))) ++ (((rows10 ++ rows11) ++ (rows12 ++ (rows13 ++ rows14))) ++ ((rows15 ++ (rows16 ++ rows17)) ++ (rows18 ++ (rows19 ++ rows20))))) ((((rows21 ++ rows22) ++ (rows23 ++ (rows24 ++ rows25))) ++ ((rows26 ++ rows27) ++ (rows28 ++ (rows29 ++ rows30)))) ++ (((rows31 ++ rows32) ++ (rows33 ++ (rows34 ++ rows35))) ++ ((rows36 ++ (rows37 ++ rows38)) ++ (rows39 ++ (rows40 ++ rows41))))) (C6Projection.checkJoin cut (((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ rows6) ++ (rows7 ++ (rows8 ++ rows9)))) (((rows10 ++ rows11) ++ (rows12 ++ (rows13 ++ rows14))) ++ ((rows15 ++ (rows16 ++ rows17)) ++ (rows18 ++ (rows19 ++ rows20)))) (C6Projection.checkJoin cut ((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ((rows5 ++ rows6) ++ (rows7 ++ (rows8 ++ rows9))) (C6Projection.checkJoin cut (rows0 ++ rows1) (rows2 ++ (rows3 ++ rows4)) (C6Projection.checkJoin cut rows0 rows1 rows0OK rows1OK) (C6Projection.checkJoin cut rows2 (rows3 ++ rows4) rows2OK (C6Projection.checkJoin cut rows3 rows4 rows3OK rows4OK))) (C6Projection.checkJoin cut (rows5 ++ rows6) (rows7 ++ (rows8 ++ rows9)) (C6Projection.checkJoin cut rows5 rows6 rows5OK rows6OK) (C6Projection.checkJoin cut rows7 (rows8 ++ rows9) rows7OK (C6Projection.checkJoin cut rows8 rows9 rows8OK rows9OK)))) (C6Projection.checkJoin cut ((rows10 ++ rows11) ++ (rows12 ++ (rows13 ++ rows14))) ((rows15 ++ (rows16 ++ rows17)) ++ (rows18 ++ (rows19 ++ rows20))) (C6Projection.checkJoin cut (rows10 ++ rows11) (rows12 ++ (rows13 ++ rows14)) (C6Projection.checkJoin cut rows10 rows11 rows10OK rows11OK) (C6Projection.checkJoin cut rows12 (rows13 ++ rows14) rows12OK (C6Projection.checkJoin cut rows13 rows14 rows13OK rows14OK))) (C6Projection.checkJoin cut (rows15 ++ (rows16 ++ rows17)) (rows18 ++ (rows19 ++ rows20)) (C6Projection.checkJoin cut rows15 (rows16 ++ rows17) rows15OK (C6Projection.checkJoin cut rows16 rows17 rows16OK rows17OK)) (C6Projection.checkJoin cut rows18 (rows19 ++ rows20) rows18OK (C6Projection.checkJoin cut rows19 rows20 rows19OK rows20OK))))) (C6Projection.checkJoin cut (((rows21 ++ rows22) ++ (rows23 ++ (rows24 ++ rows25))) ++ ((rows26 ++ rows27) ++ (rows28 ++ (rows29 ++ rows30)))) (((rows31 ++ rows32) ++ (rows33 ++ (rows34 ++ rows35))) ++ ((rows36 ++ (rows37 ++ rows38)) ++ (rows39 ++ (rows40 ++ rows41)))) (C6Projection.checkJoin cut ((rows21 ++ rows22) ++ (rows23 ++ (rows24 ++ rows25))) ((rows26 ++ rows27) ++ (rows28 ++ (rows29 ++ rows30))) (C6Projection.checkJoin cut (rows21 ++ rows22) (rows23 ++ (rows24 ++ rows25)) (C6Projection.checkJoin cut rows21 rows22 rows21OK rows22OK) (C6Projection.checkJoin cut rows23 (rows24 ++ rows25) rows23OK (C6Projection.checkJoin cut rows24 rows25 rows24OK rows25OK))) (C6Projection.checkJoin cut (rows26 ++ rows27) (rows28 ++ (rows29 ++ rows30)) (C6Projection.checkJoin cut rows26 rows27 rows26OK rows27OK) (C6Projection.checkJoin cut rows28 (rows29 ++ rows30) rows28OK (C6Projection.checkJoin cut rows29 rows30 rows29OK rows30OK)))) (C6Projection.checkJoin cut ((rows31 ++ rows32) ++ (rows33 ++ (rows34 ++ rows35))) ((rows36 ++ (rows37 ++ rows38)) ++ (rows39 ++ (rows40 ++ rows41))) (C6Projection.checkJoin cut (rows31 ++ rows32) (rows33 ++ (rows34 ++ rows35)) (C6Projection.checkJoin cut rows31 rows32 rows31OK rows32OK) (C6Projection.checkJoin cut rows33 (rows34 ++ rows35) rows33OK (C6Projection.checkJoin cut rows34 rows35 rows34OK rows35OK))) (C6Projection.checkJoin cut (rows36 ++ (rows37 ++ rows38)) (rows39 ++ (rows40 ++ rows41)) (C6Projection.checkJoin cut rows36 (rows37 ++ rows38) rows36OK (C6Projection.checkJoin cut rows37 rows38 rows37OK rows38OK)) (C6Projection.checkJoin cut rows39 (rows40 ++ rows41) rows39OK (C6Projection.checkJoin cut rows40 rows41 rows40OK rows41OK))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h42 h76 h120 h97 h124
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = false := Bool.eq_false_iff.mpr (fun e => h42 ((C6Projection.modelSeenZ z d' w' 42 (by decide)).mp e))
  have m76 : Higher.Six.model (C6Projection.ofZ z) d' w' 76 = false := Bool.eq_false_iff.mpr (fun e => h76 ((C6Projection.modelSeenZ z d' w' 76 (by decide)).mp e))
  have m120 : Higher.Six.model (C6Projection.ofZ z) d' w' 120 = true := (C6Projection.modelSeenZ z d' w' 120 (by decide)).mpr h120
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  have m124 : Higher.Six.model (C6Projection.ofZ z) d' w' 124 = false := Bool.eq_false_iff.mpr (fun e => h124 ((C6Projection.modelSeenZ z d' w' 124 (by decide)).mp e))
  apply Case0.close hs hc sub
  intro k hk
  change (0x102000000000008000000000100000000000000001000000000000000000000 : Nat).testBit k = true at hk
  rw [show (0x102000000000008000000000100000000000000001000000000000000000000 : Nat) = (2^84) ||| ((2^152) ||| ((2^241) ||| ((2^195) ||| ((2^248))))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [m42,m76,m120,m97,m124]
