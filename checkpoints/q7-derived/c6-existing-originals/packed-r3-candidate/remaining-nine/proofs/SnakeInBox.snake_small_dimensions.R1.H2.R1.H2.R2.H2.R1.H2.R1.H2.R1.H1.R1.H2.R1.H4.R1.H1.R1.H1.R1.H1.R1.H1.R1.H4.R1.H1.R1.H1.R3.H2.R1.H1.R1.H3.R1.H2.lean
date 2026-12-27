import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1_H3_R1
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
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x10601c02803,0x2041081101201401802003,0x2a03402803,0x8a03402803,0x4a05402803,0x8a05402803,0x8a09402803,0x2082102202402803004005,0x4e05c03803,0x8e05c03803,0x8e09c03803,0x20c2182302602c03804007,0x9204404807,0x5204404805,0x9204404805,0x5206408809,0x9206408809,0x920a408809,0x12222408809,0x3a04406805,0x5a04406805,0x9a04406805,0x5a0740880d,0x9a0740880d,0x9a0b40880d,0x1222340880d,0x5e04407807,0x9e04407807,0x5e07c0880f,0x9e07c0880f,0x9e0bc0880f,0x21c2382702e03c03c05006,0x12223c0880f,0x87903,0x1220440780d,0x12204407809,0x1220840880f,0x1220c40880f,0x1220840880d,0x1220c40880d,0x12208408809,0x1220c408809,0x12214408809,0x1220c410811,0x12214410811,0x12214418811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0x3a0640a805,0x6a0740c815,0x6a0640a805,0x12a0d40c815,0x4504a03403805409004,0x720d40c815,0x8a903,0x3e0640b807,0x6e07c0c817,0xae07c0c817,0x6e0640b807,0xae0640b807,0xae0dc0c817,0x12e0dc0c817,0x12e15c0c817,0x12e15c1b817,0x22c2582b03603c05c09006,0x22c2581b01e03005c09006,0x720dc0c817,0x8b903,0x720640b815,0x1320640b815,0x1320e40c817,0x1320840c815,0x1320e410819,0x2302602c0380400640a008,0x2302602c0380400640b008,0x2302602c0380320580a008,0x2302602c0380400640b014,0x2302602c0200320580a008,0x2302601c0200320580a008,0x2301601c0200320580a008,0xf21641c819,0x8c907,0x8c911,0x13607c0e81b,0x1360ec0e81b,0x13616c0e81b,0x13616c1d81b,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x17626c1d81b,0x1b626c2d81b,0x8d903,0x8d915,0x8d917,0x3a06c0a80d,0x7a0740d815,0xba0740d815,0xba0f40e81b,0x2382702e03c0400740a00c,0x3e06c0b80f,0x7e07c0d817,0xbe07c0d817,0xbe0fc0f81b,0x23c2782f03e04007c0b00e,0x4207c0c811,0x820840f811,0xc20840f811,0x420740c811,0x820840e811,0xc20840e811,0x820840c811,0xc20840c811,0xc210410811,0x6a0b414825,0x14a0b414825,0x6a0a412805,0xca0d414825,0x14a0d414825,0xca0d416825,0x14a0d416825,0x2482903203405809411004,0x2482903203405009411004,0x2482903202c05009411004,0x2481901a02c05009411004,0x720d414825,0x92903,0x6e0bc14827,0x14e0bc14827,0x6e0a413807,0xce0dc14827,0x14e0dc14827,0xce0a413807,0x14e19c14827,0x6e0bc13807,0x14e0dc17827,0x24c2983303605c09c11006,0x93903,0x620a413825,0x1520c414825,0x1520e414825,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a01c03005209812008,0x2501a01c03005209812008,0xf21a41c829,0x94919,0x760bc1682b,0x1560bc1682b,0x1560ec1682b,0x1561ac1682b,0x1561ac1782b,0xda0f41682b,0x2582b03603c0600b41200c,0x2582b03603c05a0a81200c,0x2582b03603c0600b41500c,0x2582b03603c0600b415024,0xfa1b41e82d,0x96919,0x96929,0x7e0c417827,0x7e0bc1580f,0x7e0bc1380f,0xde0fc17827,0x25c2b83703e05e0a81300e,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0xfe1bc1f82f,0x97919,0x97929,0x620bc16811,0x620bc14811,0x820c417811,0x620b414811,0x820c416811,0x820c414811,0x760dc1a833,0xe60dc1a833,0x2642c83903a06c0cc11012,0x2642c83903a0680cc11012,0x2641c81d0360680cc11012,0x720dc1a833,0x9991b,0x7a0d419825,0x7a0d419815,0xea0f41a833,0x6a0cc12815,0xea0d419825,0xea0d419815,0x7a0d412815,0xea0f41a825,0xea0f41a815,0x16a0f41a815,0xea0d412815,0x16a0d412815,0x16a1d41a815,0x2682d03a03c0700d412014,0x2682d03a03c06a0c812014,0x2682d03a03806a0c812014,0x2682d03a03c0700d419014,0x2682d03a03c0700d419024,0xf21d41c835,0xfa1d41e835,0x9a919,0x9a929,0x9a92d,0x16e0fc1c837,0x7e0dc19827,0x7e0dc19817,0x16e0fc1b833,0xee0dc19827,0x16e0dc19817,0x7e0dc13817,0xee0fc1b827,0xee0fc1b817,0x16e0fc1b817,0x16e1dc1f837,0xee0dc13817,0x16e1dc1b827,0x16e1dc1b817,0x26c2d83b03e0700dc13016,0x26c2d83b03e0700dc19016,0x26c2d81f03806e0c813016,0x26c1d81f03806e0c813016,0xfe1dc1f837,0x9b919,0x9b929,0x820e41b835,0x720dc1a829,0x720dc1a819,0xf20e41b835,0x820e41b819,0xf21041c837,0x720dc14819,0xf20e41b829,0xf20e41b819,0x1720e41b819,0x1721e41c837,0x820e41a829,0x820e41a819,0xf21041c835,0x720d414819,0xf20e41a829,0xf20e41a819,0x820e414819,0xf21041c829,0xf21041c819,0x1721041c819,0x1721e420839,0xf20e414819,0x7e0f41d81b,0x7a0ec1581b,0xf60f41d81b,0x7e0ec1581b,0xf60fc1d81b,0xf60ec1981b,0xf60ec1581b,0x820f41d835,0xfa1041e83b,0x7a0ec1a82d,0xfa0f41d835,0x820f41a82d,0x820f41a81d,0xfa1041e835,0x17a1041e835,0x820f41681d,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0xfa0f41a81d,0x17a1f41e835,0xfa0f41681d,0x17a0f41681d,0x1822f42083d,0x820fc1d82f,0xfe1041f83b,0x820fc1b82f,0xfe1041f837,0x17e1041f837,0x820fc1781f,0xfe1041f82f,0xfe1041f81f,0x17e1fc2083f,0x7e0ec1b82f,0xfe0fc1d837,0xfe0fc1d82f,0xfe0fc1b82f,0x17e0fc1b82f,0xfe0fc1b81f,0x17e1fc1f837,0xfe0fc1781f,0x27c2f83f03f0740d81701e,0x27c2f82003f0740d81701e,0x1822fc2083f,0x9f903,0x9f91b,0x820fc1e839,0x1821041f83d,0x1821041f839,0x1821041e839,0x1821041c831,0x500600410780e018020,0x5006004107c0e018020,0x5006004107c0f018020,0x5006004107c0f01c020,0x5006004107c0f01c030,0x2803002083e0780e018020,0x5002083e0780e018020,0xa0911,0xa0919,0xa091d,0xa091f,0xa0929,0xa092d,0xa0935,0xa0937,0xca13424845,0x9a12422805,0x5106206409811421004,0xa2903,0xa2915,0xae13c24847,0xce13c24847,0x9e12423807,0xce15c24847,0xae12423807,0xce12423807,0x28c3183305609c11c21006,0xa3903,0xa3917,0xd212423845,0xd212423809,0x1921a424847,0xd216424845,0x1921a424845,0x290320340580a012422008,0x290320340580a012423008,0x2903203405009211822008,0x2903202c05009211822008,0x290320340580a012423044,0x2901a02c05009211822008,0xf21a42c849,0xa4919,0xa491d,0xa4929,0xa4941,0xb613c2684b,0xd613c2684b,0x2943283505a09c12c2100a,0x2943283505a09812c2100a,0xa5903,0xa591b,0xba13425845,0xda13425845,0x9a12c2280d,0xda17426845,0xba1342280d,0xda1342280d,0x19a1b426845,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0x2983302e05009a1282200c,0x2983303605c0a013425044,0x2981b02e05009a1282200c,0xfa1b42e84d,0xa6919,0xa6929,0xa6941,0xbe13c25847,0xde13c25847,0xde17c2784b,0xde17c27847,0xbe13c2380f,0x19e17c27847,0x19e1bc27847,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c3382f05009e1282300e,0x29c3383705e0a013c25046,0x29c1b82f05009e1282300e,0xfe1bc2f84f,0xa7911,0xa7919,0xa791d,0xa7929,0xa7941,0xa7949,0xa213c26811,0xa213c24811,0xc214427811,0xa213424811,0xc214426811,0xc214424811,0xe616c2b853,0x548690720b414c21012,0x548690720ac14c21012,0x5486905a0ac14c21012,0xa9903,0xa991b,0xa9933,0x1ae1dc2c857,0xbe15c23817,0x1ae17c2b847,0xee17c2b817,0xee15c23817,0x1ae1dc2b817,0x2ac3583b05e0ae14823016,0x2ac3583b05e0b015c23016,0x2ac3583b0580ae14823016,0x2ac3583b05e0b015c29016,0x2ac3582f0580ae14823016,0x2ac3583b05e0b015c29046,0x2ac1d82f0580ae14823016,0xc217c2c857,0x1be35c2f857,0xab919,0xab929,0xab92d,0xab937,0xab941,0xab94d,0xab94f,0xc21642b849,0xf21842c857,0xc21642b819,0xf21642b849,0xb215c24819,0xf21642b819,0x1b21e42c857,0xf21842c849,0xc216424819,0xf21842c819,0x1b21e430859,0x1b21842c819,0xf216424819,0x1b21e42c819,0xbe1742d81b,0xba16c2581b,0xb614c2581b,0xf616c2981b,0xf616c2581b,0x2b43683d05e0b816c2904a,0xfa1842e85b,0xfa1842e84d,0xc21742681d,0x1ba1842e84d,0xfa1842e81d,0x1ba1f43085d,0x5706e07c0ba1682601c,0xae903,0xc217c2d84f,0xfe1842f85b,0xc217c2b84f,0xfe1842f857,0x1be1842f857,0xfe1842f84f,0xc217c2781f,0x1be1842f84f,0xfe1842f81f,0x1be1fc3085f,0xfe17c2b84f,0x1be17c2b84f,0x1be1fc2f857,0x1be1fc2f84f,0x1c237c3085f,0x1c21842e859,0x580700610b816028020,0x580700610bc16028020,0x580700610bc17028020,0x580700610bc1702c020,0x2c03803085e0b816028020,0x580700610bc1702c050,0x5803085e0b816028020,0xb0905,0xb0907,0xb0911,0xb0919,0xb091d,0xb091f,0xb0929,0xb092d,0xb092f,0xb0935,0xb0937,0xb0941,0xb0949,0xb094d,0xb094f,0xb0957,0xb095b,0x1c619c32863,0x1c61ac33863,0x1c61cc33863,0x1c61cc35863,0x2c41c8350660c818c21022,0xb1903,0xb1915,0xb1917,0xb191b,0xb1925,0xb1927,0xb1933,0xb193f,0xb1945,0xb1947,0xb194b,0xb1953,0xda1a432863,0xea1a432863,0xd219431845,0xd219431825,0xda19431845,0xda19431825,0xea19431845,0xea19431825,0xca18c22825,0xde1a433863,0xee1a433863,0xd219c31847,0xde19c31847,0xde19c31827,0xee19c31847,0x2cc3983b06e0d019c23026,0xb394f,0xf21a433849,0xf21a433829,0xd219c24829,0xf21a432849,0xf21a432829,0xd219424829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0x5a0740780d219832028,0xb4903,0xf61b435863,0xf61bc35863,0xde1ac3184b,0xf61ac3184b,0xf61ac3182b,0xd618c2582b,0x2d43a83d06e0d81ac2502a,0xfa1b43584d,0xfa1b43582d,0xfa1b43284d,0xfa1b43282d,0xfa1b42682d,0x1da1f43684d,0x5b07606d0d41902602c,0x5b07607c0da1a83202c,0xb6963,0xfe1bc3584f,0xfe1bc3582f,0xde1ac2782f,0xfe1bc3384f,0xfe1bc3382f,0xde19c2782f,0xfe1bc2782f,0x1de1fc3784f,0x1de1fc3782f,0x1de1bc2782f,0x5b87706f0d41982702e,0xb7933,0xee1d439863,0xf61d439863,0xea1cc31853,0xea1cc31833,0xf61dc39863,0xf61cc31853,0xf61cc31833,0x2e43c83d0760e81cc29032,0xf21dc3a873,0xfa1e43a873,0xf21d439835,0xfa1d439835,0xfa1e43a865,0xfa1e43a835,0x1ea1f43c875,0xf21d432835,0x1ea1e43a835,0xfa1d432835,0x1ea1f43a835,0x5d07a07c0ea1c832034,0x5d07a0780ea1c832034,0xba903,0xba91b,0xba927,0xba953,0xba963,0xfe1e43b873,0xf21dc39857,0xf21dc39837,0xfe1e43b867,0xfe1e43b857,0xfe1e43b837,0x1ee1fc3c877,0xf21dc33857,0xf21dc33837,0xf21dc2b837,0x1ee1e43b857,0x1ee1e43b837,0xfe1dc39837,0xfe1dc33857,0xfe1dc33837,0xfe1dc2b837,0x1ee1fc3b837,0x1ee1dc2b837,0x2ec3d83f0770e41982b036,0x1f23dc3c877,0xbb903,0xbb91b,0xbb93f,0xbb963,0xbb975,0xf21dc3a869,0xf21dc3a859,0xf21dc3a839,0xf21dc34839,0x1f21e43b869,0x1f21e43b839,0xf21d434839,0x1f21e43a869,0x1f21e43a839,0x1f21e434859,0x1f21e434839,0x1f21e42c839,0x5e07c0790e81a02c038,0x5e07c0790ec1a02c038,0x2f03e03c8760e81a02c038,0x5e07c0790ec1d02c038,0x5e07c0790ec1d034038,0x5e07c0790ec1d034058,0x5e03c8760e81a02c038,0xbc911,0xbc919,0xbc91d,0xbc91f,0xbc929,0xbc92d,0xbc92f,0xbc935,0xbc937,0xbc941,0xbc949,0xbc94d,0xbc94f,0xbc957,0xbc961,0xbc96b,0xbc973,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61fc3e87b,0x1f61f43d86b,0x1f61f43d83b,0xfe1ec3585b,0x1f61fc3d86b,0x1f61fc3d83b,0x2f43e83f07b0e41a82d03a,0x2f43e83e07b0e41a82d03a,0xbd91b,0xbd953,0xbd963,0xfa1ec3a86d,0xfa1ec3a85d,0xfa1ec3a83d,0xfa1ec3683d,0xfa1ec2e83d,0xfa1d43683d,0xfa1d42e83d,0x1fa1f43a85d,0x5f07e07d0e81b02e03c,0x5f07e07d0f41b02e03c,0x5f07e07d0f41d02e03c,0x5f07e07d0f41d03603c,0x5f07e07d0f41d03605c,0xbe919,0xbe91d,0xbe929,0xbe92d,0xbe935,0xbe937,0xbe941,0xbe949,0xbe94d,0xbe94f,0xbe957,0xbe961,0xbe979,0xfe1ec3b86f,0xfe1ec3b85f,0xfe1ec3b83f,0xfe1ec3783f,0xfe1ec2f83f,0xfe1dc3783f,0xfe1dc2f83f,0x1fe1fc3b83f,0x5f87f07f0ec1b82f03e,0x5f87f07f0f41b82f03e,0x5f87f07f0f41d82f03e,0x5f87f07f0f41d83703e,0x5f87f07f0f41d83705e,0xbf919,0xbf91d,0xbf929,0xbf935,0xbf937,0xbf941,0xbf949,0xbf94f,0xbf957,0xbf961,0xbf979,0xbf97d,0x21441803,0x21c41803,0x12a23442883,0x15226448889,0x19226448889,0x1922a448889,0x3205409811221842008,0x15a2744888d,0x19a2744888d,0x19a2b44888d,0x3305609c11a2284200c,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x3385709e11e2284300e,0x12223c46811,0x12223c44811,0x14224447811,0x16224447811,0x1a224447811,0x12223444811,0x14224446811,0x16224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x16228448811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x13625449883,0x1aa2744c895,0x1aa2d44c895,0x1aa2644a815,0x1aa2d44e895,0x1aa2d44a815,0x3505a09c12a24842014,0x2d04e09812a24842014,0x1b23544c895,0x1ea3545a895,0x16e27c4c897,0x1ae27c4c897,0x1ae2dc4c897,0x16e2644b817,0x1ae2644b817,0x1ae2dc4f897,0x1ae2dc4b817,0x3585b09e12e24843016,0x3584f09812e24843016,0x2d84f09812e24843016,0x1722dc4c897,0x1ee35c5b897,0x13225c4a889,0x1722644b895,0x13225c4a819,0x1b22844c897,0x1422644b819,0x1722644b889,0x1b22644b889,0x13225c44819,0x1722644b819,0x1b22644b819,0x1722844c895,0x1422644a819,0x1722644a889,0x13225444819,0x1722644a819,0x1b22844c819,0x1b226444819,0x1b22e44c819,0x3605c0a013225044018,0x3605c0a013225844018,0x3605c09912c25044018,0x3605c0a01322584a018,0x3605009912c25044018,0x2e05009912c25044018,0x3605c0a01322584a088,0x13e2744d81b,0x1762744d81b,0x1b62744d81b,0x17627c4d81b,0x1b627c4d81b,0x1b62ec4d81b,0x3685d09e13826c4908a,0x1422744d895,0x1ba2844e89b,0x13a26c4a88d,0x17a2744d895,0x1ba2744d895,0x1ba2744d88d,0x1ba2f44e89b,0x3705e0a013a2504601c,0x14227c4d897,0x13e26c4b88f,0x17e27c4d897,0x1be27c4d897,0x17e27c4d88f,0x1be27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x14227c4c891,0x1822844f891,0x1c22844f891,0x1422744c891,0x1822844e891,0x1c22844e891,0x1822844c891,0x1c22844c891,0x1c230450891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x3905a0a814a28842024,0x390560a814a28842024,0x1722d4548a5,0x16e2bc548a7,0x15e2a453827,0x16e2a453827,0x16e2bc53827,0x3985b0ae14e28843026,0x3985b0a814e28843026,0x398570a814e28843026,0x1722a4538a5,0x15229c52889,0x1d22a4538a5,0x1d22e454829,0x1d22a444829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a05c0a914c29044028,0x3a0580a914c29044028,0x3a05c0b015229852028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1762bc568ab,0x15e2b45582b,0x1762b45582b,0x1762bc5582b,0x3a85d0ae1562884502a,0x3a85d0ac1562884502a,0x3a85d0ae1582ac5108a,0x17a2b45588d,0x1da2f4568ab,0x1da2b45588d,0x1da2b45582d,0x1da2f4568a5,0x1da2b45288d,0x1da2f45688d,0x1da2b44682d,0x3b05e0b015a2904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x2f0580ad1542904602c,0x3b05e0b015a2a85208c,0x17e2bc558a7,0x1de2bc558a7,0x1de2fc578ab,0x17e2bc5582f,0x1de2fc578a7,0x1de2bc5388f,0x1de2fc5788f,0x1de2fc5782f,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b8580af1542984702e,0x3b85f0b015e2a85302e,0x2f8580af1542984702e,0x1822fc588af,0x1622bc54891,0x1822c457891,0x2c457891,0x1622b454891,0x1822c456891,0x2c456891,0x1822c454891,0x2c454891,0x30458891,0x1762dc5a8b3,0x16e2d459833,0x1762dc59833,0x3c85d0b616628849032,0x3c85d0b416628849032,0x3c85d0b61682cc51092,0x1722dc5a8b3,0x1722d459895,0x17a2d4598a5,0x17a2d459895,0x1ea2f45a8b3,0x16a2cc52895,0x1ea2d4598a5,0x1ea2d459835,0x17a2e45a895,0x1722d452895,0x1ea2e45a8a5,0x1722d44a835,0x1ea2e45a835,0x17a2d452895,0x1ea2f45a8a5,0x1ea2f45a835,0x1ea2d452835,0x3d05e0b816a2904a034,0x3d05e0b51642904a034,0x3d05c0b51642904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1822f45c8b5,0x1ee2fc5c8b7,0x1722dc53897,0x1ee2e45b8a7,0x1722dc53837,0x1722dc4b837,0x1ee2e45b837,0x17e2dc598a7,0x17e2dc59897,0x1ee2fc5b8b3,0x16e2cc53897,0x1ee2dc598a7,0x1ee2dc59897,0x16e2cc4b837,0x1ee2dc59837,0x17e2dc53897,0x1ee2fc5b8a7,0x17e2dc53837,0x1ee2fc5b897,0x17e2dc4b837,0x1ee2fc5b837,0x1ee2dc53897,0x16e29c4b837,0x1ee2dc53837,0x1ee2dc4b837,0x3d85f0b71642984b036,0x3d85f0b816e2984b036,0x3d85c0b71642984b036,0x3d85f0b816e2c84b036,0x3d85f0b816e2c853036,0x2f85c0b71642984b036,0x1822fc5c8b7,0x1822e45b8b5,0x1722dc5a8a9,0x1722dc5a899,0x1f22e45b8b5,0x1822e45b8a9,0x1822e45b899,0x1f23045c8b7,0x1822e45b839,0x1722dc54899,0x1f22e45b8a9,0x1722dc54839,0x1f22e45b899,0x1f22e45b839,0x1822e45a8a9,0x1822e45a899,0x1f23045c8b5,0x1722d454899,0x1f22e45a8a9,0x1822e454899,0x1f23045c8a9,0x1f23045c899,0x1f22e454899,0x3e05c8b61682a04c038,0x17e2f45d89b,0x17a2ec5989b,0x17a2ec5589b,0x1f62f45d89b,0x17e2ec5989b,0x17e2ec5589b,0x1f62fc5d89b,0x1762cc5589b,0x1f62ec5589b,0x3e85f0bc1762c85503a,0x1822f45d8b5,0x1822f45d8ad,0x1fa3045e8bb,0x1822f45d83d,0x17a2ec5a8ad,0x1fa2f45d8b5,0x17a2ec5a83d,0x1fa2f45d8ad,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1822f45689d,0x1fa3045e8ad,0x1fa3045e89d,0x1fa3045e83d,0x17a2d45689d,0x1fa2f45a8ad,0x17a2d45683d,0x1fa2f45a83d,0x1fa2f45689d,0x3f05e8ba1682b04e03c,0x3f0600bd1742b04e03c,0x3f0600bd1742d04e03c,0x1822fc5d8b7,0x1822fc5d8af,0x1fe3045f8bb,0x1822fc5d83f,0x1822fc5b8af,0x1822fc5b89f,0x1fe3045f8b7,0x1822fc5b83f,0x1822fc5789f,0x1fe3045f8af,0x1822fc5783f,0x1fe3045f89f,0x1822fc4f83f,0x1fe3045f83f,0x17e2ec5b8af,0x1fe2fc5d8b7,0x17e2ec5b83f,0x1fe2fc5d8af,0x1fe2fc5b8af,0x17e2dc5783f,0x1fe2fc5b89f,0x17e2dc4f83f,0x1fe2fc5b83f,0x1fe2fc5789f,0x1fe2fc5783f,0x3f85f8ba16c2b84f03e,0x1822fc5e8a1,0x2023045f8bd,0x1822fc5e841,0x2023045f8a1,0x2023045f841,0x2023045e8a1,0x2023045e841,0x400608bc1702c050040,0x400608be1702c050040,0x400608be1782c050040,0x400608be1782e050040,0x400608be1782e058040,0x3045f0bc1702c050040,0x400608be1782e0580a0,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x1aa334648c5,0x1d236464849,0x1d232444849,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x1da3746688d,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x1de37c6788f,0x1de37c6784f,0x3b86f0cf1943184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x3b86f0d019e3286308e,0x3bc688cf,0x1a233c66891,0x1c234467891,0x34467891,0x1a233464891,0x1c234466891,0x34466891,0x1c234464891,0x34464891,0x38468891,0x1b635c6a8d3,0x1ea3746c8d5,0x1ba3646a895,0x1ea3646a895,0x1ea3746a895,0x7a0dc1aa34862094,0x7a0d81aa34862094,0x6e0d81aa34862094,0x7a0dc1b0354690c4,0x1c23746c8d5,0x1f23d46c8d5,0x1fa3d46e8d5,0x1ee37c6c8d7,0x1be3646b897,0x1be3646b857,0x1ee3646b897,0x1ee3646b857,0x1b235c4b857,0x1ee37c6b897,0x1be35c4b857,0x1ee35c4b857,0x3d86f0d71a43184b056,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x3d86f0d81ae34863096,0x1fe3dc6f8d7,0x1c23646b8d5,0x1b235c6a8c9,0x1f23646b8d5,0x1b235c6a899,0x1f23646b8c9,0x1f23646b899,0x1c23646a8c9,0x1f23846c8d5,0x1c23646a899,0x1c23646a859,0x1f23646a8c9,0x1b235464899,0x1f23646a899,0x1f23646a859,0x1b23544c859,0x1c236464899,0x1f23846c899,0x3e0700d91ac3204c058,0x1be3746d89b,0x1f63746d89b,0x1f637c6d89b,0x3e86f0dc1b63486505a,0x1c23746d8d5,0x1ba36c6a8cd,0x1fa3746d8d5,0x1c23746a8cd,0x1fa3846e8d5,0x1c23746a89d,0x1c23746a85d,0x1fa3746a8cd,0x1ba3546689d,0x1ba3546685d,0x1fa3746a89d,0x1fa3746a85d,0x1fa3746685d,0x3f0700dd1b43304e05c,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1c237c6b85f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1fe3846f85f,0x1c237c4f85f,0x1be36c6b8cf,0x1fe37c6d8d7,0x1be36c6b85f,0x1fe37c6d8cf,0x1fe37c6b8cf,0x1be35c6789f,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6789f,0x3f86f8da1ac3384f05e,0x3f8700df1ac3384f05e,0x3f8700df1b43384f05e,0x3f8700df1b43584f05e,0x3f8700df1b43586705e,0x1c237c6e8d1,0x2023846f8dd,0x1c237c6e8a1,0x1c237c6e861,0x2023846f8d9,0x1c237c6c8a1,0x1c237c6c861,0x1c237c68861,0x1c237468861,0x2023846e8a1,0x2023846e861,0x1c237450861,0x2023846c8a1,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x400708de1b836068060,0x400708de1b8360680a0,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x3e4748c9,0x3e4748a9,0x3e474869,0x3a4648a9,0x3a464869,0x3a454869,0x1f23a4648a9,0x1f23a454869,0x3e0748e61c832054068,0x4047c8e9,0x3f4768cd,0x3f4768ad,0x3f47686d,0x3b4668ad,0x3b46686d,0x3b45686d,0x3f0768ea1c83305606c,0x4047e8ed,0x3fc778cf,0x3fc778af,0x3fc7786f,0x3bc678af,0x3bc6786f,0x3bc5786f,0x3f8778ea1cc3385706e,0x4047f8ef,0x3bc768e9,0x404778ed,0x404778e9,0x3bc748d1,0x404778d1,0x404768e9,0x3b4748d1,0x404768d1,0x404768b1,0x404748d1,0x1001d83a0680b0,0x1001dc3a0680b0,0x1001dc3b0680b0,0xee1d83a0680b0,0x1001dc3b0740b0,0x1001dc3b0740d0,0x800ee1d83a0680b0,0x1fa3e47a8d5,0x1f23d46a8b5,0x1f23d46a875,0x1fa3d46a8b5,0x1fa3d46a875,0x1ea3545a875,0x3f07c0f51e43905a074,0x1fe3e47b8d7,0x1fe3e47b8b7,0x1f23dc6b8b7,0x1f23dc6b877,0x1f23dc5b877,0x1fe3dc6b8b7,0x1fe3dc6b877,0x1fe3dc5b877,0x1ee35c5b877,0x3f87b8f21cc3585b076,0x3e07b8f21cc3585b076,0x3f87c0f71e43985b076,0x3f87c0f71e43986b076,0x2023e47b8f5,0x1f23dc7a8e9,0x1f23dc7a8b9,0x1f23dc7a879,0x2023e47b8d9,0x2023e47b879,0x1f23dc748d9,0x1f23dc748b9,0x1f23dc74879,0x1f23dc6c879,0x1f23dc5c879,0x2023e47a8e9,0x2023e47a8b9,0x2023e47a879,0x1f23d4748b9,0x1f23d474879,0x1f23d45c879,0x2023e4748d9,0x2023e46c8b9,0x2023e46c879,0x1f23a46c8b9,0x1f23a46c879,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x3e47b0f41d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fa3ec6d87b,0x1fa3ec5d87b,0x1fe3ec6d87b,0x1fe3ec5d87b,0x3f87d8f21d43685d07a,0x3f07d8f21d43685d07a,0x3f87e0fb1e43a85d07a,0x3f87e0fb1e43a86d07a,0x2023f47d8f5,0x2023f47d8dd,0x1fa3ec7a8ed,0x1fa3ec7a8bd,0x1fa3ec768dd,0x1fa3ec768bd,0x1fa3ec6e8bd,0x2023f47a8bd,0x2023f47a87d,0x2023f4768dd,0x2023f46e8bd,0x2023f46e87d,0x1fa3d4768bd,0x1fa3d45e87d,0x1fa3b46e8bd,0x1fa3b46e87d,0x1fa3745e87d,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x2023fc7d8f7,0x2023fc7d8df,0x2023fc7b8bf,0x2023fc7b87f,0x2023fc778df,0x2023fc6f8bf,0x2023fc6f87f,0x1fe3ec7b8ef,0x1fe3ec778df,0x1fe3ec778bf,0x1fe3dc778df,0x1fe3dc778bf,0x1fe3dc7787f,0x1fe3dc6f87f,0x1fe3dc5f87f,0x1fe3bc6f8bf,0x1fe3bc6f87f,0x1fe37c5f87f,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x4007f8fa1ec3b86f07e,0x4007f8fa1ec3b86f0be,0x4047f8fd,0x2023fc7e8c1,0x4047f8f9,0x2023fc7c8e1,0x2023fc7c8c1,0x4047f8e1,0x4047f8c1,0x2023fc708c1,0x4047e8f9,0x2023f47c8c1,0x4047e8e1,0x4047e8c1,0x2023f4708c1,0x4047c8e1,0x4047c8c1,0x2023e4708c1,0x404708c1,0x808fe1f83e0700c0,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c690cc196,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a8348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x7f8fe1fa3f07d8fa1f03dc7b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0xca814,0xca894,0xcb816,0xcb896,0xcc818,0xcc898,0xd2824,0xd28a4,0xd3826,0xd38a6,0xd4828,0xd48a8,0xd582a,0xd58aa,0xd682c,0xd68ac,0xd782e,0xd78ae,0xd9832,0xd98b2,0xda834,0xda8b4,0xdb836,0xdb8b6,0xdc838,0xdc8b8,0xde83c,0xde8bc,0xdf83e,0xdf8be,0xe0840,0xe08c0,0xe28c4,0xe38c6,0xe4848,0xe48c8,0xe58ca,0xe684c,0xe68cc,0xe784e,0xe78ce,0xe98d2,0x1d5,0xeb856,0xeb8d6,0xec858,0xec8d8,0xee85c,0xee8dc,0xef85e,0xef8de,0xf0860,0xf08e0,0xf4868,0xf48e8,0xf686c,0xf68ec,0xf786e,0xf78ee,0x1f1,0xfa874,0xfa8f4,0xfb876,0xfb8f6,0xfc878,0xfc8f8,0xfd87a,0xfd8fa,0xfe87c,0xfe8fc,0xff87e,0xff8fe,0x201,0x100900,0x7c8d712e1e42b817,0x608a513210412819,0x648a513212412819,0x608a713210413819,0x5b8a91320dc14819,0x608a913210414819,0x708a913218414819,0x7c8a91321e414819,0x7e8a91321f414819,0x648ad13212416819,0x608b313210419819,0x6b8b313215c19819,0x648b51321241a819,0x608b71321041b819,0x648b71321241b819,0x6b8b713215c1b819,0x708b71321841b819,0x7c8b71321e41b819,0x608bd1321041e819,0x7c8bd1321e41e819,0x648c113212420819,0x6b8c113215c20819,0x708c113218420819,0x748c11321a420819,0x768c11321b420819,0x778c11321bc20819,0x7c8c11321e420819,0x7d8c11321ec20819,0x708c913218424819,0x7c8c91321e424819,0x7e8c91321f424819,0x7c8cd1321e426819,0x7c8cf1321e427819,0x6f8d713217c2b819,0x708d71321842b819,0x748d71321a42b819,0x7c8d71321e42b819,0x7d8d71321ec2b819,0x7c8df1321e42f819,0x768e11321b430819,0x7c8e11321e430819,0x7d8e11321ec30819,0x7f8e11321fc30819,0x7c8ed1321e436819,0x708c114a18420825,0x7c8c114a1e420825,0x7c8c114e1e420827,0x708c115218420829,0x7c8c11521e420829,0x7c8d71521e42b829,0x7d8c11561ec2082b,0x7c8c11661e420833,0x648c116a12420835,0x6b8c116a15c20835,0x708c116a18420835,0x7c8c116a1e420835,0x7d8c116a1ec20835,0x6b8c116e15c20837,0x708c116e18420837,0x7c8c116e1e420837,0x708d716e1842b837,0x7c8d716e1e42b837,0x7c8e116e1e430837,0x708c918218424841,0x7c8c91821e424841,0x708cd18218426841,0x708cf18218427841,0x708d71821842b841,0x748d71821a42b841,0x7c8d71821e42b841,0x768e11821b430841,0x778e11821bc30841,0x7b8e11821dc30841,0x7c8e11821e430841,0x7d8e11821ec30841,0x7f8e11821fc30841,0x7c8ed1821e436841,0x7c8ef1821e437841,0x7c8f71821e43b841,0x708cd19218426849,0x7c8e11921e430849,0x7e8e11921f430849,0x7f8e11921fc30849,0x7c8e119e1e43084f,0x7c8e11ae1e430857,0x7d8e11ae1ec30857,0x7d8f91ae1ec3c857,0xb,0x8b,0x13,0x93,0x4c018,0x23,0xa3,0x54028,0x1902a024028,0x1f02a03c028,0x1802b02002c,0x5602c,0x5702e,0x5a034,0x5b036,0x60040,0x64048,0x6604c,0x6704e,0xd4,0x6b056,0x70060,0x7c078,0x7e07c,0x7f07e,0x1f03203c048,0x3506604c,0x1f83303e04c,0x8304600c,0x15f20d,0x1692bf,0x1732d3,0x17d2e7,0x1872fb,0x88050020,0xc9187a21,0x19c325,0x1a6339,0x1b034d,0x8c058030,0xdd9b0a31,0x1c5377,0x8e05c038,0xe81c5a39,0x1da3a1,0x1e43b5,0x1ee3c9,0x91863046,0xfc9eea47,0x9286504a,0x2033f3,0x1021f9a4b,0x94068050,0x107203a51,0x107a04a51,0x94869052,0x21841d,0x21941f,0x10ca0ea53,0x9606c058,0x111a18a59,0x112219a59,0x22d447,0x22e449,0x23745b,0x23845d,0x24146f,0x242471,0x24b483,0x24c485,0x9b07606c,0x12b24ba6d,0x12ba4ca6d,0x2604ad,0x2614af,0x26a4c1,0x26b4c3,0x2744d5,0x2754d7,0x9e87d07a,0x27f4eb,0x13fa74a7b,0x140100,0x14527fa81,0x515,0x81042004,0x295205,0x81843006,0x29f52b,0x29f207,0x150295a07,0x8284500a,0x15529fa0b,0x155aa0a0b,0x2b4555,0x2b5557,0x84849012,0x15fab4a13,0x1602b5a13,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x8784f01e,0x2dd5a7,0x2de5a9,0x16f2d3a1f,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x88851022,0x1742dda23,0x174adea23,0x1752dfa23,0x175ae0a23,0x2f25d1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fc5e5,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3065f9,0x3075fb,0x3085fd,0x3095ff,0x31060d,0x31160f,0x312611,0x313613,0x31a621,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x325637,0x192b1aa3b,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x32f64b,0x33064d,0x33164f,0x33965f,0x33a661,0x33b663,0x343673,0x344675,0x345677,0x34d687,0x34e689,0x34f68b,0x35769b,0x35869d,0x35969f,0x3616af,0x3626b1,0x3636b3,0x36b6c3,0x36c6c5,0x36d6c7,0x9686d05a,0x1bb36ba5b,0x3776db,0x1bbb6ca5b,0x3806ed,0x3816ef,0x99072064,0x38b703,0x1c5b80a65,0x1c6381a65,0x99873066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x9a87506a,0x3a172f,0x1d0b96a6b,0x1d1397a6b,0x3ab743,0x3ac745,0x9c879072,0x3b6759,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x1a863508c3a8bf70a240a345eb8c9217ac2fd4df78e262aec4244df58d0a2af44244df38e22262435c40938c16024c6254df181b60f441dd4def9026212a6f6c71113021ae2479c68311e636aa6f5c3a51b3537a638889850d7117ee32486410bfe17ea6f3c98b10cd379661f86091855378e61886a38d4630fa6f0c5f30f6218fa6efc11304a611cc0e685a10b1d377607480e48fab03243ea4ddb8c0e1e643214dd98cd618426ebc7e7109137564e689b1138d374e4d48702934327244d089cc805703f4015812e9ba30fd41f94dcf871a156a6e6c79f0c0e19026e5c7d91099372607c81469b8f20244264dc5809a370e020806c9b8322ac30088ac9b7f013403646178c8e185c31f4dbd822604c26ddc4b307e536e6557892312d936de55c8db5920e25aa6d9c6071b5536c655f8981139136be2f987b50c7d36b60898da09b5716d43d286409b531e642f986449b4f126c4f04da5923628de4928652913b22744818a3711f936766ce83f292f316d44bc4da38d0625aa430c8e710c221b26cdc3c11b2316ac2c74ccb897a12641bd8508826b044c07c81348017002c6cd48f791ee3642664cccb199136864c089830261367e21f89c68c2702443094d9d87ea004a6ccc52d0a5e0fca6cac3a10976163a4bec1f912f7126427e49798f721b0a4bbc0f506ea0ef247dc5b710d523e62e0887491ef36546cc800b9b3a367c6d18da08013002c4be80089137002c4bd80089133002c4bc8008912f002c4bb8008800f23ec003489591f2001a449c8f7000d003e44d800e91232264007488f912e003a446c895001d222e449800e90bf2244007485d911e003a42dc88d001d2166445800e8007002c42f800290af002c42e80028fa7002c42d80028fa3002c42c80028f9f002c42b80028f9b1f4c00347cb8fa2001a3e4c7cf000d1f1e3e680068f8b1f2c00347c38f92001a38cc7c7000d1c5e3e280068e2b1f0c00347138e32003a388c717001d1c3e38a800e8e1b1c4c007470b8e22003a384c70f001d1a36386800e8d171c2c00746898e12003a343c0030d1a002a342c68b001d1a0e344800e8d031a1c007467f8d0a003a33ec683001d19ee340800e8cef19fc00746758cfa003a339c67b001d19c633b80068cdf19d4003466d8ce6001a335c671000d199e33780068ccb19b400346638cd6001a330c667000d197e33280068cbb198c003465b8cc2001a32cc65f000d195e32e80068cab196c00346538cb2001a002c0070cae0012328c0070caa0012327c0070ca60012326c0070ca200122f7c0070c9e00122f6c0070c9a00122f5c0070bde000a2f4c5ed001d003600785eb0019179e00785e90019179600785e70019178e00785e50019178600785e30019177e00785e10019177600785df0019176e00785dd0019176600785db0019175e00785d90019175600785d70019174e00785d50019174600785d30019173e00785d10019172e00785cf001917262e5800e8b8f172400745c38b8e003a2e0c5c3001d16fe2e0800e8b7716fc00745b98b76003a2dbc5b9001d16d62db800e8b6716d40014001800616cc00045b1800616c4000448b89160022244c4890011121e2438008890b1214004448389060022240c481001111fe23f800888a31144004444f889e0022226c44d0011112e2258008889311240044447888e0022214c4290011109e2138008884b1094004442388460022210c4210011107e20f8008883b1074004441b8836002220cc4190011105e20b8008882b1054004441388260022208c4110011103e2078008881b103400443f387e600221f8c00907e2002a1f7c00907de002a1f6c00907da002a1f5c00907d6002a1c3c38700090e161c2800487070e0c0024381870200121bfc37f00090c9e193800c864b0c94006432386460032190c32100190c7e18f800c863b0c740064215842a0012109c213000908461088004841f083c002420d841a0012105c20b00090826104800482e705cc006417182e200320b7c16f001905b60b6800c82d705ac006416982d2003207bc0f7001903d607a800c81e703cc00640f181e20032077c0ef001903b6076800c81d703ac00640e981d20032073c0e70019038e071800481c3038400240df81be001206ec0dd0009036606c800481af035c00240d581aa0012069c0d30009032e00280cb000d032600280c9000d031e00280c7000d031600280c5000d030e0618004818300140608006817f001405f8006817b001405e80068177001405d800680e70034039800e80e30034038800e80df0034037800e80db01b4006406b801a01ac0074069801a01a40074067801a019c0074065801a01940074063801a018c0074061801a0184007405f801a017c007405d801a0174007405b801a016c0074059801a01640074057801a015c0074055801a01540074051801a0144007404d809a0032025c04b00190126024800c808f011c0064045808a0032021c00d0086003a020c041001900fe01f800c807b00f4006403b8076003201cc039001900de01b800c806b003401a800e806700cc006403180620032017c02f001900b6016800c805700ac006402980520032012c0250001008e011800080430084000401d803a000200dc01b0001006600c8000802f005c0004015802a0002009c0130001004600080110005) (ReplayFast.packedGroup 6 0x8ac236855105ca0394734c28f1d15379e629871106f63114628889b112e10f421d89c9138e11d422f858f133e166434780a90b6a1ada69dcc4d146e0dec38787af1a7234ba51bc8570fa212f426284c9146e314a69ccc4d0d0a226c44c8c29184a2b140078db9122e314c4908927124a090462386531cf621544048c3b08e626bc2c785ad09fe10f44e44d2f8f5e1c3c5eb8c53097a2b146074d1f8c3227e2607cbd70d0a22640048c29184a215c3e88e3d1096194c40889250cce27e44674bd78d0a30a4612880b1566212a48bc685158a003c4b647b7989a236c1bd8c490f9e234c42b8dc1120e23fc4848099185230943e889d70f6e22a42fc85f3122e1c3c3428ac3181e38f442588490ca6199c3a08925119e25b44658a0d0bc62f5c35b4c0f989a2b0c342870f0f6e000461488570fa203cc5ea8beb17fe029c2cc8b7518a612f41208c59141a303c4b688cb0bc6023c30a86670d6e1d0442a4c0f98a61c3c49389510b1e303c6d84c59800230a442b87d1119a23244928c21811e18525bac8570fa2278c51bc9231199245e1bd8c51113600040048c2910ae1f4462080f3014e0a0455f89170482090c62989e3124623344678a9d16ea2fbc30a8c210c9e291248bcc410f6e09cc13b807102e205cc0b6822d187230ec3478981001e272435f86b70dde175c37448db9892234c62789d70f6e2afc62789811451218662788570fa2023404788cb12a626045144099989230a461288570f9e07ac0f181ed03ce077c04c8c4f188230c461e88d70e1e37044eb88a90bf217dc2f988db1a3e2184057806f01ea34bc62685e3158623fc4b689119c7a28da430cc4f13ae310446b83cf10c231345618981145121866278c410e1e347c46b8c29184a215c3e880f507220c9c4308685158623fc4ab8e3d1096194c40e866718a6232c1d083c691b7079c6188c430b72236a430cc4d072221846228325077521866268391189e1f441dd8073064e310c4c08860872b278c6294391872a0e4448b891118b134be2fb8c3118821c3c62788d7000222646148c25185e01bc07a8c4d158623fc7208e3d109621244f386530e82205c3608d278d421a9a68fc8d7188230a461288570fa20dcc1b58c4d0d0a2b0c47f8849109639ec68bc6670ce2232a46dcc430fa21f3c0f581e7189e30c446d8de69a1f12ec1b484fe9a0f0a1c09946eb8d1619d42e185e88d9b1b8c375813d0d9933f6014829d056d33e642489bd0dc533be262808d1cd213fa19ec33f067a0c1205ecd391a6234a46908d191a22342467d8cef19e633e467e8d0719ee343c2f68d1719da347c05e8d271a6e34ec6974e9f8ea218043a94e9d93022afc4e34e9b8dce1c643714e99818a16fc3344e978cee24bc4b74e958d4a0492730c0f51cc116ce32c85b30bf9237651888a31455182e30588dd0c811fbe2dd87ef0cd13a4e034805d05ce0b941c382911d23030c747c0cd002534166168c2f1a0933666118c2519b1338e6138c2919c53a3603380590892113c0b04e8b8a5a14bc298853307e60fec0614e89801e2b144e44e87801e2abc4e44e85809a05360b48dc28293052402f814c9d070c8c17582bb089a008c6ce4e81844603dc2ad857b077539fe06280ef01b509de13b806704f139f6471890512d539ee3eb87e90ca539e63f888549cef126411185090a3a09e273aca95135a163a6dcc00f1b7123c626284bb187e204c629437d86ea0df41bd8c4d18863124447868511e130d64be849906da14144f98c4a8d2300342f08c34820b1a440828c3898ab17742eb8c358f9e1f4443446978bb2175c3248c2a8d0f1a1c61c8c3d020a1a5a619cc55186610f461a4c55887e110462a4e738cea19f43294e7185320c12737c5ff0c91009e02280269cdb278c4f784fe9cd703d404683651cd314340544e6780b2057a732c04d02bd398e098851309f938ee1cf8299077a0b6c1f083e51c7539861b3808d0151397e190808d073e02a472ec3cf0779396e4bf89e311b628aa72cc7db0fe6194a72bc0f5005e02340f380b286cb13141b284fe9cab1c4c558884a922f245448b4e5381ee05cc0ff827c9ca30e3419283ba9c9f1174726c2290ab5392e26389fa9c930a6415b4dbf82d636fa723c3a5078d0f061e0806907893916114827c9c87065c0c981469b870c946e14e418f66275c5174e3f8d021ef44254e3d90961c544244e3b85760b5c18442db87860f341f083e500da0aec16d83089c730f3c0544135887604d271bc1131c6b10ec09848fd819623f2719c0930c2138c60b3815e9c5f201c40886529c5b06740d6812e98af224c32948d1919223444654917922e0e4462b4e2b83ca131427f4e298fca29ba708c84910961f6c7084e278b821b8a712c5d90dc5388e4ca8a6c9c43102c1f94e1f923e194a6dbc00f1b6d387612382729c3729cc53687cd112a194a70cc5270779385e3f5826110a938563f58e1390aa202e4058e11903a194a707c6710f92001c3294de592fe2ad45144c3789620fca3fdc0931bc908de3fd87ed046e30da706c527077537c60628df09c1717443244e0987420ef2703c71b0ca538163f58df49c07172c3714e018e621e426dac7b90d0217aa55ec995138d23c655e8db48c8f1a0c47886469bff0f941824dfd860a169c2c746a182461a826fdc7090d1e1b026fcc49307e5))) ((.seq (ReplayFast.packedGroup 6 0x248449380b1188e0a042cc82770b1e1c3c23a89811d1125466268c4911a6313c5ba8c53048230f42d88c2910ae1f3c484890718a2088c7528921124e25446238ead156622a403d85fd0c6e254c7554ab3920a3114483890b13b22aca756cc530ae216bc13b858f0e1e11d46d84ea5989231344828c45120e242c0798c3d11a6215c3e888cb119a3a8c4ec8ea49b4b312462688d318523094620870f0f761a145618e3d109225c448488ff0ca6249448b4971989231344698c29184a215c3e788ab12e2196c6d248618342313c2888c3d1892313446988570f9e2184455807b1bce2afc007896a9d5331344fe800f12d53a9e2d1858e90c306844b980f3189e144461e8c49189a234c04c85b11852215c3e78909120e31441118ea7115201ec2fe863710c202cc1408ea913c6314c120827715863aae4c08a289d53313c42b87d1119e254c5174ea7989a241c6288223120a311448580f311a6215c3e889d91d4a2324467808d1246314c1208ab30ae2159413b8b9f01513a966288223189a27fc4f18c5304822acc2b885af04ee09f4387816d122e3a2461d89271ce925ce6278511187a312462688d301323a8c4ea89d9157e25cc62889e31182088c62989710482242c4828c45156615c448b82769d47312442b87cf115222b4484869c92e7023c0798c4f0a2230f46248c4d11a602640008c2910ae1f3c4ea8c5104462afc75189731156248c492807b0c3e1a7462986151bce02cc32d82410ebe1dec4b58281001a215413b4973989a234c751897192e6179c4b84ea3989e27544ec8c4d11a6242c4828c451d4618ac4c08a2a9d4703cc6278c4d01521594559cc510446156c22f8711001e3a7234ecc3d0b6230a403d861f0bf906862888c3d189231344698099000230a442b87d10f9e0dec0d08ab3115622a44858909120e23fc24f8c510d3a285c50e8a031706088c751808f1d4a23345f78bbd0c2a19dc007896c9d4b0dec5018c5104463a8c047892312a2230c62982410e223a9413b8ba917d63162752c22301e6285c24f82810ae202a42ad8bcb138d3a8e07988570fa22324467808d17fe2ef449180a918a60a04607c24104ed2e0e6148c2510ae1f44620870f0d0a38f44258653124a199c4674ab383420dec2888c3d1892313446980990b6230a403d8de717063a8c484890711fe17f462886370c3e1264281850d1566303c007896c981f0dec24c85030b5a1474491892718a61c445c98223048209dc2c78ba71d112e4e6078c409567226400488570fa2254c46788cb011a2e4c05989f901e62acc6204ea3987a312462688d3112e002442b87cf115a127c6db89e09707313461e807b1bce312446988570f9e2e0c4568a17001e25aa6f3c5b1185219fc34185fc970730f403d8c4d11a6225c00085b1113230a442b87d1185e24242fe8b83172e18dc2da8683177a187c465895112a61c446f686b71b62271c35086870dba1a9c37b85e88343144461e8c49189a234c2d88c2910ae1f443e781a11436283445488ad00f624242fe8bbd1a77187c46441a1887a0dec2888c3d18923134469809910ae1f3c0d08c51120e22b4455849f00f614042868db711b701bc34180a6834310f41bd8511187a312462688d30132126428085ad0a1a146428f869d00f6068442b87d111b6029c059861f1723023446848db989a01bc6dc41a1987a01ec62688d30b6230a40d0806f01e6310438788db12362b14007896b121217f431b8c0e91b7245c62641bb910a311a0d0cc3d00f6226400488570fa2029c059861f011a021446489f90376070c5c881a3034208c44658c53185a000c6118c271242249c623831f0b1e164c15a841d0f6f11b4745469d9892225c00488570f9e22ac454890713c114466248c4d11a6026444c800910ae1f3c6e08909120e23fc62888db06f61edc51b8d3b188203cc28887b50d3a1e5c6f3843d19de1dc462c892313f1379e626800f0e2231040798a3706f6226400487d30fa2379c62989f9048231640468cef015210ec140859903ae14341398277039a140c0b686a10a9e30ec35e85950b26173c4d68927075e221c6234de7989a003c3888a3706f6000444c8c2f12462abc6dc87710bbe10ec35e89c90d4226943534511989a241c6288905188a0dec469890911fe34ec6208a37001e1c44079889b112e14444918aaf1b72177c3418771087a10ec35b8de7138d1dc642b87d109fe33bc28688cb011e02a2288c90718a22414622837b1882234c51b871101e6242c44c800918a609042888771087a10ec75186bf1d4a1e0c4fc4ea58d7e215c3e888cd119e02343c08b8a9d4731043478693187205c4020845d045217ec1394b8b8d7e1adc35085b5039a075c05447719882314c12080f310ae1f4427f851d0a3609cc13b8171045a088c61c868f1d3e1dc446688cf011a33bc3b78b8b039d1dc644c80090ee227e2288cc4118a609046288c4506f628dc00780f3064630b40018c231132309c00488570fa2254c4908927124a311c288808d011e021446489f90f063a8427f851d0b5a148413982770b1e164c02f822b08da154473482e49d431c446228c511136225c21e843b138e1afc6f3c45f0d1e267a288cc5106f6310407985111bce13fa288cc53188231141918c2d0006308c613851d0b5a1444290827304ee163c2c9805f00b6) ((.seq (ReplayFast.packedGroup 6 0x30a461288570f9e36dc0078db918a614446278abf12da25ac4908927123624944848905188e194c18f84cb18821c4c5088e3d0f661ef4267875502720c5c2fe88a914322804677836b011a0a64054805914160c122fec5b1185201ec2fe44cf98821c4c6228c4718a63144007889b112e22642208e89138e282c4d7845f1012372c4cf44cb989a3124469800f0a22313c55f896d123630a4612896b121224943298921188e249c6dc8c531b6e31440ea81a11862026442b87d101e605cc12084cb0882133c2d18a0b0b1e27a426888c9145618ac6774a0b88e611d461d868d1391133e6298c47157e226c44c827304fa1c4c744822308ea30f466589ae8997312462688d31b6e31446dc8c5304820684618817301e6003c2888c4f157e25ac4828c4512da246c6148c25121224943298921188e242c04c8bff0d1a282c26584d1099e2e4c13e8ccb044630f25c9c7d111a6215c62789e9119230c40b98c51185a000c6118c27050e15c409781310392045c62c862b145e275c4ec8c3d044600ac07f855b002611546e84a0b813206846248c4d11a636e4629800f0a22313c55f896d1242311c5ff868d1b6e31441208c3102e603cc4b58905188a246c6148c2512122494329892703aa226c44b88570fa21f3c4b98c3d13ae22a403d85f31726029c058836b011e232466582870b4604bc0988e750226046c4e589c908be282c4cf86c50fbe1a5438187c50ea1332e13987b310121d725ffc241186205cc61d811308e6013471881309727314c140859904fa163c13987dd08e61c4c3d98855101230ea4b9cc53048230c40b98c2d0006308c613822304fa0a1c2d1812f026200ac2c7859301fe046408b801308ce14b46e84511989231344698db918a636dc62881d5034230c404c837b146e10ec2888b9302e625cc3898bfe92e70904079837b1892215c3e782731cee14744b98c3d09fe30d64eb88a897ff31344698db918a60904618817301e636dc6288a37001e30a46128ac5122e25ac493891b124a24243298c350262044c08d8c3b10122ffc27f851d0b5a09f473a82290e061b1461c4bff97522fac5ff8c58986b0a1c2ce851304fa164c2a78508972731344698db718a230c421d8a3706f636e4629800f185230946208ac50e26245c4b5891b124a24243298e3d14221d5428984ff19961ecc61e4a11988205bc0b58c3918761f646e34755988238f4618812f0262044c61d8809109a1f643aa8c3901f230f2288cc4d1892234c51b8db9001e22640048c29184a14446208ac50e26245c4b5891b124a24243298e3d14221d844fc4511989a312446981a11862075421d8db918a60264079817304821444389868d04e630ec1438dbc8a23312462688d31b72314c12081a1186205cc0798db718a2075421d8a37001e026444d8899001230a461288570f9e14444fc8abf141a2844501896d12d622a4490891b124a2424329897304e61d7440489c9187611dc4d7497380f60dec140851d014e332c4a8c5f318791d76139827d0fba2152288c17301e610ec6268c4911a628dc1bd8c510ec2279c4a8886109fe30f448488ff0a3a34e413941d5834230c46248c4d11a6026444c80091852309442b87d10f9e310c447886d10d6177c2e785e10b6e14446278a37087e36dc6dc8c5118a61d744fc86190efa1e0c3b087c101e605cc1208b8311962484493891b124a311c430890912a6194c4a88c3d03aa09cc3eb885483ab314c61882870b4604c42c7811308ea07524a8c17301e6313c1118c350a3a09f2430cc51189e312444b800910ae1f3c4568dc11b4d1f066208ac510951d766268c4911a61f3c3e88c43111e21ac2ef8511189e21b40d08c31087e36dc6288db918a628dc2db85e10b9e02646148c2510c225b44b58921124e246c4928909188e194c3ae895100ce05cc5c18cef17251d766278a37048209641298c411726213461d87550e321f043ae870492a3314c621888f0f9e1f444368c31189e10fc51b886b0b6e17842e7895112e631045c98cef06da13fc2d685130b1e04c42398475023630ec40486fc80f717e403d8c3c99df215c3e888c90ebe31624b9cc4f18861f3c3e8888f10d616dc079827304fa1f744b98b8386da33ba4b9cc430f9e1f44447886b0b6e17842ef8857119231643af877b10a925466298c4f146e30c4143851d0b4604c427f858f0226046c1b684751876316441186fc90c331244698c4f146e215c3e887cf158a31040798173048209cc28e84ff0a0a0db424d88cd12a622b2288cc4d1886223c3e787d11892234c4bf886c866f046c0eac6fd187506866248c4d11a61f443e781a11886223c2dc886a8343312462688d3034228dc62789e903aa310438787bb0d0a2b0c71e884912e2242447f8b8283ab06846268c4911a628dc62789e90a2230f442b87d1066e314c26881d5119231444ea8ea2866f06846268c4911a628dc62789e910ae1f444918b75119e0cdc4b941d5844631244698a37189e27a404c88570fa21f3c0ea84d1119223340478861130228ac4a989510c3e22aa4a8c0f31892215c3e78ac312a609dc455828100f602c2430ca37189e27a43df87a718b106862888c3d18923134469809910ae1f443e781a1189e3694079886106d62dd4629824112a222b445589d500f631446f382231d522324466808f0c3e) (ReplayFast.packedGroup 6 0x1c4c42a884904c2088c462827d02e6260461848c581ea0a041ef8dcb17420eea345c9d518a2275c61e89d90722235c66580f513c627a44f389ff18a61a2c75188c507420f1c1e78e610c962e7c2f088489d47314c42b87d111963a8c38988489d47023c07a824104461c4c42a886d1a7618a45d083bb07be0f7413e81cd02e62dec6e7c6b918611a2e6298c510722255c1dd83df0d1619c442788550482088c038827c8d17314c1d6889312ae0e446148c251296373c329890f188a3a8c424884f0d16096441c4ea387760f7c62882411d02088c22f827d00e2374642e89c69b9f255c1dd83df18a6224c62885ef123221646e782411d02088c13e80711336271a6e7c7131c791f766d38c490342176c1c888d7199603d404c8c2d0006308c6138c29184a215c3e887cf0bca259c3408675077615ec2d583cf014e02a47308dcb00f6023c042808913c627a45e588a91196314c4eb89d513b228044fe8893187a3144739807700f2032400980cd018614c42af859304461f7412c88509b4f312446b87cf03420dcc3e88c4312fe219a68bcc4910ae1f3c3d987bd143222a4509c65d0bf921b642b87d11a2d176e0d08c4911ae332c04c8c2910ae1f443e788ad1b8222ac4ea807b18a2176c2d988170bda19f432d8be718420dcc1b38c4318ae219c50c89ff1426215469d88c890cf219c2f1886c9a771dec5da4c5798861f443e7800d0bc221aa610c0f5014e0f3c5e04be797ce30761d6894318a52f9e5e588570fa2233446783a1176a314c3bd87a117ce2ab44274bcb90ae1f444f189e718a62ed41d683a111952f061de83c7071a2e6a5dac001185230825cdc7d30f9e311444588768bb72754628807b13b2235c66580f50fa6215c3e887cf0f7a17c430f8635140e278c4f489ff13fa314c34e88cb075a2ed41b98b9b077a0f1c4af8911071a176c5dec87718892e6e3898b9a976b1f443e7886718852e6e62987bd18a230f407a83df07b62e6c1208223033a09f45bb817317671adc6184b9b8b5615ec62983ad0d021ef46288c3d1852309471f8e3d1092096433882330b1e194c4008935188e11d44e489cf111a26746e78c4492231a046148c251742246c488469d81ea2ee4046836707421a72503c0f510ae1f4446488cf177202341b38bb70d3b397405946159892235c42b87d10f9e1a742f3800d0c2a2ef450388ad1156280c69d4615834218541e783751892235c07a809910ae1f3c0538dcb00f6280c4544a078f7a2ea450388490cc22e6a503cbbd1892235c42b87d10f9e281c50b88c90c3e22a25cdcba9177a1ef462488d71852309442b87d10f9e38fc71e8707140622a430f88cb1126287633886528e0f30a461288570fa22324466860518ad1a760d0861507aa0f3c2bd83751892235c04c8c29184a1f4c42b87d10f9e1a744eb89d513b2285c50e8a03143630f46288dcb178a1a045de8ba91192233430f86290c0a22ac43783911126310c09a8b9b0cc2156c48c865317962ecc71e85db10e904d642788490e0e01c4387870b187630c409a8c388d3b0dd462488d701ea215c3e887cf115222b403d865d014e2f1431b861f0c622ef45d488c911962344503889317821a745da894b0ce21c4c71f4bf1887630c234ecba918523094623893f0ca61c4c71e461586ea312446b8ccb01ea000461487d310ae1f443e7869d178a30745f88da718b2314c50188ad0722255c4b08e471196311c04788830cca185234ec3751892235c66580f50fa6215c3e887cf07760ef41c888ad1b8222ac4ea8a0300f631447288c450d3a21dc42c8c4707520e7c466469d9852215c3e886590b661a745e088ce90bf31143e987d10f9e217c43785d710ed332e3e887cf00e60c9c665886d1885372e07a88570fa202a47308dc7811e23226d3cc1d16e9332e193897f1885307e1c88907121a0eec1928c4491b7250c466467f98a6278c07a889b0002002461488570fa223344678e61011a0d9c09c83cf0cfe185432786510cce2a7454c8a451346307c6238321073e0f0a33fcc530ef61e8454c8a2b134a260c4c08c3b099730c40eac16b1b7906866248c4d11a6132c33f8683102e241c6288001120a31142f285e712c607540d08c31199611044e3845f0876313c4aa890b0d0a31040b9867700de026461488570fa21f3c6d288a91452236c2fe879b06d630844654da598a231044eb89d9187a088c69cc27117df15c42ad48db834230c40ea8ccb0876313c2658c4d1892234c33f8683102e258c4aa8685188205cc33b806f0132215c3e788a917de01ec62988db04820a041394ccb9892313446984cb0cfe1a0c40b895500de075404c8ccb189e0dec51b87709997312462688d3099619fc341881712c625540d08c310d0a31040b9867700de075404c88570fa21f3c66589d7115201ec5f78c53048209cc14088db01620dac04788ca97df000461488570fa2278c5ba88cf011a18545f7875f145d332e62684cb0cee30a4612867f1892234c341881711fe194c4828c45120e242c0d086850bca1764037809910ae1f3c61e85fd115227645c9cc4118a2088c618817304e20a1c2b8812f0ab6393c080845f1d3630e240bcc4910ae1f3c6e085fd1155020603e80810025144608c8117002605dc6e844cf9852309440488170ca5132e0ea81a11862312462688d30132))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x2cc04688d11196314c5c8c9f9075a2e541de49ef989e0dd407a89ef183e12646284a07989e132444c800910ae1f441e78527016613fc046843b11a230c44fc87831be527be627837501ea215c3e88503035614346298b910165236e624849b00f606840db83270096313c1ba80f50132226c44b80a705020f3c28685d30a0613fc21d8c310e22176c1c8865d183e0eec6288965120a23fc4b089c7188a117c4cf85fd1392236c1a98c3b134a26a46298e47188d236e000896112ce2594627843b18621c4444c8c2f0f5e34bc3158ea117d2133c693462b8f5e1f9c42a435386a631022edcc4910ae1f3c45689dd10c1174e42b87d1146e12f426284c912ee236c629449b834206dc193804b189e0dd407a80991892226400488570fa21f3c45588a9072222cc628849b0ba6176c62984bd0a0614342938e611b962a8468f88ca8bb7313c1ba80f510ae1f442ed86239cc202a404788d08bb7313c1ba83cf0a1a176c4f785028ba700244598897189e314424d89e1036e0c9c1ba80f50002226442b87d1185e06ac62985d307be149c28184fd098a132421d88c91862188c314862b0c0e1c4435b86b90d1e1d0c3508c390d4e1a744afcc41119f08a40b882708d3b2ac440c88548ba706dc19381ab18a60e44627837501ea30a461288570fa2176c1dd89ef12ca259c48288ff12c224245dc8c4511a2181431585d31742202c73d884e8ba7313c1ba85030afa147462880f51882393c61c870d1392269461d835382da08fc13941ab8722313c1ba80f51132002425e85030a4e176c1dd8bc9172a27e2025c1a101ea026462487d310ae1f443e788d71996012c62081ab13c6314c1208353115622a41c889d713aa27644ff89fd0d162a8461e8c51036e088c1b9827717960eec1e3857112c20e942ad8c471106174c6d64353809631040d589e318a609044f481a11892235c66580f5013201ec1a983df0b560f3c13b827300e205cc0b68171186230ec61c8981036e0dcc05385f30d3a30f41d68e750446314455a87dd932a273a1a9cc4900f606ac4f18c530342235c66580f501320d4c1c88aa10d3a2f2c1b98c4312fe06da1a9cc4900f6012c62081ab13c6314c12089e90342235c66580f50132215c3e788ad1b8227544ff89fd187a314411182770502168c0db8373014e1a741d683bd0b1e257c4908a0b188d06de3e887cf10ce310a0d5c04b1882068462488d7199603d404c88570fa21f3c50385db115a370445589d513b230f403d867f0fba31441118817050206ac2f6827104ee068c038817302da09040db8c311876314c5da8981134a23244678e8706ce0d4c1de45db81ea1f4c42b87d107222a844668367078e176c1dd4aa192ae30741df4a078096068462488d7199603d404c88570f9e0f3c3ee88ab11520e4434547dd81ea215c3e8807b0cfe39846e380b08d1715ec1ef8c4113ae27544ec8c3d18a2088c138827700e205cc0b68241186230ec6298981134a156c7488aa9139d19fe03d861f140d18562e488808bb70e7c4b08bb917da233c6238c591769012e34587dd1b4e31240d085db0722185446b8ccb01ea0264560804b18a6278c7558e4113aa276461e8aa1078e0eec4a18b75177219fa550cc510466314c4f18ac10e261984665857b079e0f541f0855f1b961ef472d8a2b1886260c4c082b706761c1c14c8c4713462efc49e8aa0867730c471e87d902e630e412bc0f9025d012e56087130bb61a2c33087dd1b4e31240d083910c2a235c665809910ae1f3c19d88a913ae27544ec8c3d18a208cc5cc8cef04ae0f3c0254257872203d46148c2510ae1f441e383bb075a0e8447f8ba1119638f430286528097314466580f50af60f941e983e10ab6157c748804b0166023c503864b13fe027e2f189c680973a4407a809f00ee01e475680c70756095c072804b0092311c61d885d1352272a756ce910a6214cc61680031846309c06180cd00263a8c4c1897f18860adc15a82a3082a3a2a751c9c7139e21744488c47074a011c23a8305053a310a748c99b08be31126d6c8570fa22ee44ab8961178623344ff89c699df314407a8c2d0006308c6138bcb0af60f3c2af80a7015214cc298807700f202140448e909797332c07a87d310ae1f441e383bb074a0eb41d08961188e220c46685c717952e6666580f50f7a28046e583cf078e0eec1d08cee867719841c888d7114a01ec19d87b30f7a17f219dcac10e26332c07a87d310ae1f445178a29130625fc4c08c4318622e6434e80a705860f3c15b83c707760cec1d28bcb12c23a8c4654b998cc203d44ab889307760f7c1e780a717ce212c5cc824102e609f25f3cc29184a1c5450e468b8fba369c62481a10bb60e4430a88d7199603d404c868b114a01ec32e8eab18a62f9c4ab88930e262b041dd83cf07aa029c3de8a29109221544c084cf186230ec0b98dac9d57312446b89e3155a28bc68b8a3297cf332c07a87d30fa21a7405383cf078e0eec5f383a512c2311c62cc5c711051a7642b87d10c3e1a74465468b8fba369c62481a10bb60e4430a88d70132215c3e788a918b22b043454ea98a5a14c41958ea58662004a62ccccb01ea1f4c42b87d10f421ef45008dcb079e0f1c1dd8be712ae258462c88cf073e3a8e33288c59106311a345c9d518a2275c61e839111ae332c07a868b1456) ((.seq (ReplayFast.packedGroup 6 0x31241c88c310e222a5c54a8a81090b273c24287af1882090413b827301aa017c0b880811872006c4ce82e4890b30c438886b7140e1a3c6208c39048205c4139444d90ae1f4422688c7152a2a044e4444d94f62a344e443e98fa61f44623893d03850be63e987d112860e94127cc470387268c42e88848377068462481ab11aa310c19388d911a6012c627837501ea02643e987d118a612f40dd84ff087630c40e1807b014e0f3c4bb83a1074a0eb42268c4710ba220c2e785c7176a1d7c3c08df2838731240258c4f18a612f404c81a106ea06ac46988d511b206ec28183ed188613fc21d8c310e22225c21a8d7b113210bc6c1843d064e03d400088570f9e229c1c883bb0b560f3c1f183e107d2398405380a9011e02140448cd1084a30f417c844d049e124424081c318a2164c3f0824104b231043d78abb10a1093e62982eb049d11366188c4f18a612f444c80090fa6215c3e883a5075a311c463885d13f2220c3c187610713173c6f9424f98a630b40018c23184e165c2c98253049e30ec4d6849f08ce0fcc1fa83fb002601d406142eb989230b40018c23184e0cb41f9852f089a111c62884a5121a12a462282eb0036004a196cc2d0006308c61383f50962004c25280751d150be662488570f9e0fb4453839118a612f46218327185a000c05f839d0102006c15d848505f214c429d8c3709490be60658c53185a000c61388570b2e164c1298c3b135a127c17c846707120fcc205832c893f1f4c3e88c4710ba1852242c0cb18a6120c2488481071231442cb82f9188e21744d589a0838730f462984bd001230a461784910902121462885930482070c62087210f5e1fac3a7449b98a630b40018c23184e12941f98e8b08ce165a040cc2d0006308c6138080884b341466c8ce30b62002403b80790932124c6668c511b2e333c48989030016335c6768d9319ba36346708d8919ce36046758d7919ea35cc67f8d6d1a16359c6898d611a36356c6918d551a56353c6998d491a7a350c6a08d471a6a35346968d531a4a356468e8d5f1a2a35946868d6b1a0635d467b8d6f0c9e030469b43ed93be127c61e41bb989e314c25e8c43064e0dd407a889900121f4c42b87d10b5a143428f85271cc2029c05483bb12ee023c04280890722035c1bf83a5075a311c46389f90f061d840e181bb087630c41f5c85d1be6173c44141bb800233446298c431a0a33646718c2d1136225c00185b11846309c00487d310ae1f4415b82b5003633340098ccf019a0a9c66b80c3054a33741f583ed07de10946708d7b1b16365c2ca8ce7001614fc6758d9311fa33c46c78d6f1b0a36046bc8d751ad635946af8d591aa635346a38d3d1a6634ac6918d1b1a26342c67f8d0119ea33dc2f68cec835706840258c4f06ea03d404c8c4910ae1f3c24d89890376314c25e84ff0a1a149c2e988ab103a0e440d58771075a255c1e041ab83560c9c46d85b71885174e6278c53097a0dd407a88990012215c3e8807b0166029c046808f0c6a232446588db172106ee025849b131206846278375013231240dd881d0c460f3c28685d309fd188e07a86230c3e18d431886371731207662488570f9e22a44ef8b9e8c530eec21fc07b072222aa0ddc099034203d40258c4f087e0dd424d898909fa14741a98c3b0a1a188c2938c490fa6215c3e887cf134a18a4468808d177202cc03d88ab07220eec1e0807306422edc0dd46298132068407a804b189e10fc1ba849b131213f428e835318762694346850d0c46149c2be8c491852309442b87cf0c3e181431488ab0722307c62888db154220740d583bb12ca258448489cb0ca62f0c4148563178e2a6a46dc7d10f9e236a2e9c8570fa2131426485d3119a0c8449e8c46887f012c24d89890342313c1ba8099189210fc5cf8bbb0bfa188c32e850d0bb613f25ddcc4f06ea03d442b87d10d02187c31a863711a22e645dd850d06c92e7e61e8c4f1892225c00488570f9e22ac45488b3093e27825ccc8570fa22344325808d00f602ca40ec391189e0dd407a80050c9a23fc1dd83cf0a4e188c1b28e6d0e0d10fe025849b131210fc5cc881d15621c4c3e78c4910ae37040d08c4f06ea03d404c8c29184a2e7c2f986810f6222a442489db13be39ec62884fd11fe24042938e5118892e7e627837510ae1f4469d8e6b11a126264c3898918652e6640e849b0096313c0d080f50132215c3e88b991a7623445fe8b829733313c62487cf10ae37041c8837501ea1f442f98ba117462e7c45488d113be18a427e85270776236e039832710d6310a21fcab10e261f3c62488571b82126c0d0804b189e0dd407a809911b610fc2f987b11152212c50389df1746147427e443f989e0dd407a88570fa2188c140850d140e1e543d78c31087e39ac73688d1119a19ac5da4a0795621c4c44d800918523094617884b10aa198411c87e70fae1fac61c817104fa090411f8c3b134a27bc32989410b862a6c37f8a4517b21b3a4f7c895126e2a6a46dcc4903421f3c42b8dc10722012c627837501ea02643e987d10ba2179c4b386810c460f3c1dd83c10642250c462462381ea215c3e88622913b029c03d88a88cff032c49b889c893706840db83270096313c1ba80f50132312444c800910ae1f4424d807b11b619fc2f9861f0c6a18dc2648c3d140e27bc2ed85030a1a) (ReplayFast.packedGroup 6 0x170443b413b809a0c9c62787d30f9e0a0405c83cf0a1a0d4c1dd84ff0a061c4c1c8843d036904ae44b8d7b000202640d080f50096313c1ba8c490356236446a8c430376234c08583e9134a30ec05b804d13620c9c44c87d30f9e04ac217843d0876360c61887110276029c14080b9079e14341a983bb0a060e440dac3ed0242311444689c710ee26640218c3902d201b2090ce851ca230e462889950fe229b205bc089053a048405480b7004d04ee624807b186206ec04c81a1009606ac46988d511b2042c1f489a51876013407a8c4f06ea397c4d389b118860c9c61680031846309c3e988570fa21f3c00980cd036a0eec4bb839106fe035c1d385d3114e030c1a983ed01920934281850d0a2e02a404788c715162a0c47e81bd187205a409d8160837b30946148e730e22225c004862b0fde278432989950cf217544e341b580023344624807b0132068402581ab11a6235446c810b18621c440dd83e9134a30ec02680f5189e0dd472f8c43064e215c3e887cf07be0f3c29383cd06a602a4281808f010a0fb446388a71516109461e80810f5e034c503806d0bbe05a409fc6b70d1e30e2095c1bb013206840258c490356234c46a88d902160fa44d28c3b009a03d462783751cbe26c46218327185a000c6118c27185230943e988570fa21f3c27f851d0afa143428585150a3e149c1a980a701520ad467e83bb12ee1c4c03d808f010a004c1c8837f01ae231c0668295114e02045458a8301860a4c47e80c902820b7c7428e7300da30e40b687f11099042e22681bb034231240d588d518860c9c46c88d30096313c1ba80f5013230b40018c23184e215c3e78301188e397c09f84ff0a1a147c29380a701520adc15a8cfd077625dc03d808505fe006c1c8837f01ae0bdc17e8013114e0204066833101860cbc0ba8c49189e0fb46168c270006308c621832709fe147c67e82b50036004c1cc829502220fd429383bb01ae0e4415b829b0a5614a428c85150a1615f43e981410cfe2a944ed81b518722654085841d051e069410e8396821730e43868c2d1136000c00487cf05260b7416f806d0256042c0d2820b041a123422983f28257225c44c898f139d042e616812b020a042a0dacc4913b62a940648003185230943e7821b034a040c07c82931862370c742871102e230ec62088191ce62a6c528884c8283312462783ed0036225c00180090fa61f3c62889e11ca208740cc8c450526223420a88790ac2266410a8149187104fe0d08c490356234c07a88d90096313c1ba809911aa06ec1808c471cbe2cdc5988b45089a2db45ae8c43064e2bac5938b4916762d8c59a88970002226442b87d10f9e30bc2178435087a10ec6c18d7b15ea30c4388813f07be0f3c29383e3079a029c054850300f6023c042808907da2b9c4638cd1114e27b42128391187a05045b58c5109221e0c34781bd139e27242ea85dd0bc61adc35e87af0d4231041a986a7119e06d441b86ed04ee08b437441b59882314461e889b001230a461789ef15361bfc3e686d5148a1d2c2a78721036a09da0dec7110c46311461e868f167e2c245878b5b15c62d345ab8b5516e22c4461680031846309c5588a7514f22c7c620835316ce2c6c46781bd00be1f744ce82e705ca0b3400d8d9c8fbb2bf461d8b0116361c443118b2d15de2d345ab8b550fa62ca442b8b330fa22c8c3e78b2116a227342ea85dd0dfe1bf437186c70d4208b457c8af1162a2b420decc41119e2bf41a98c3b16022c7c5778c3d16122c3c5ad8ae316e22c443e98b2910ae2ccc3e88b230f9e2c840048c29185e09cc13881bd036a08b42aa8af1160a2c5c3a58b4f15ae1c843628afa8f07314461c87711562257a3b8cc511136225c4e789c91d2222344cf4141985230943e9867f122624345528615188a273c61c8e8514a630ec54d88351052194a09fcc4903562354621804b189e10ec6188711087a10d421780990342234c0dd8301188e113419388d906ea03d46148c250fa6215c3e783bb12ee0e441bf83a70ba618c461c87711562273c4e485e70baa17744468c45071a0e3c628867f027e029c03d88a7149e298c54d8669101504fe5588c390e22313c616889b0006308c6138c25185e02e42868e850a0630ec40c8a9b0dfe295451c86cf02821a7409f87af018630f41fd8df88ee331246148c250fa6215c3e78c4102e209cc13882430452087c6288c3d0cfe2a944d089db15322a6c2f385d5114e22ec51c86790bee194a318c61518a239446228623911a26644e64615954a1f722e9cc4f1892215c3e782810a3a029c29fc5030a7701ec1f688a68603310c1938c4f06ea03d43e987d10f9e1214180843d087630c4388885d139226844438ab118a2172c2e48c3b06a60f7c1dd8e5107222ef2180c32706ea13fc28f8527056e0c044bb444d8376068462481ab11aa310c19388d911a6012c627837501ea02643e988570fa211345c184ff0a1a149c0548977011e250c1d288c7188e2a34242c8850baa21fa226c1bb034231240d588d518860c9c46c88d30096313c1ba80f50132225c000889910ae1f443e7842f086a10f421d8d831af630c438882f9077a0f7c1e7852707c6398405380a90a0601ec047808501120fb466888a7084a0e4461e844d0bce178c4468c450a76231c53d8a91151a121229dcc45187a))))) ((.seq (ReplayFast.packedGroup 6 0x48605480ab00ce03b403d8131025e2e7c08b80190332020206bc849017b2f9c42540b7806a00c40178c31015b310c3e887cf130a224443440999886262c47381b6801b31243e887cf001a00c40178c43186223544c28866811f01ec30f80ac811330a46128e58810b31046148c2510a2212433e880a809730ec0008899185e048c353400d83760fa4004804b189e035c25b8d970016364c44c84c31b06132426284bd034231240d588d518860c9c46c88d306ea03d404c8d0519b2338c616889b000600046118c2710ae1f4400689b1134a269c61d804d016e334466a8cdb19be3394674808512860e6c1d388c7011e08740548a9d050202e409c8165079e14341a983bb072202245da864f0bda194433180bd1ade35146a58d511aae35746b18d691ae235dc0a18c3d0242314452283930a9a14e429b84fd018610d41fd83f282431c4c6148c2513b638543f581210f5e21346228c3102da22344c98d9f1b79050e3898c3b189e0dd407a8c491136225c00488570f9e057427e8435087a10ec6bd8c311afe361c6c78d8b038217f445389e1149e29444e3884d0bba22340b6823f188a370c0b08c3902861b920e0c713113600246148c250f5e385472a8be5148905766248c29184a215c3e783ed0932229c62885fd0e7a3852044c7131876313c3af8781038a07240af816902da05ac61c884b10a230c42ef87e70fe237cc61e897b18a102160008099034203d40258c4f06ea31240d588d911aa310c0dd83e9134a30ec05b804d1346269c00480d7096e365c0058d931132130c6c184c9098a0c9c4698c2d1136000c6118c2710ae1f4461783bd07be0f3c29383e507b20f841a980a701520c1c389808f010a07040e381cb118e057c0ae86a7126e25040b4816b08a233dc61c8c311b16363c6c38d7d1af2022421a843d07e60fd40098079187a1a3c3d786be8113312403d800119a2310c627889710ae1f3c27e82b507da106400d88a71af6109409d400d825622640258c4f01ae130c6c18d890992131425e81bb034231240d588d518860c9c46c88d306ea03d404c88970002215c3e7800d049a24dc4a18941077a0f3c29383e1041a029c054898900f6021404484fd056a33dc66883ed0832006c4538d7b1b0210946bc813a849b215c3e888c7153208763338d3a841b00340dd83e90096313c06b84c9098612dc26284bd034231240d588d518860c9c46c88d306ea03d404c88570fa21f3c1ef857b079e149c1f183cd07c2029c054807b011e02240e088c7128624f410687131392273c4468c450436265c30a8c391d0a010461d821510320e4454f8a4f114d086e6228c43064e313c61680031846309c6288e91071a085402a805f0076042c16d849909fa158c21a82ab1d0508566228c2d0006308c61382e505ce006c14782cd1b390836620827304ee017c038817101aa27244e78c39111a26744ca8c4518a20e3411181b585ca005600d8080801b06ec1f480d7034231240d588d518860c9c46c88d30096313c1ba80f501322a945588c51036a005400680710e221a344e1820d186230ec1ea8e36836b310c1938c4f06ea03d46248989137a271410683cf0a4e0f8405384fd056a126400d81b4841b1f4c3e783bb1ca20e4443c8c44836b312403d8c4118860f7c1e783e1015233f40e0808101aa09da00ac1bb156231045528c510096313c06b84c9098a068462481ab11aa310c19388d911a60dd45b180f501322cd442b87d10416029c054807b011e070457188c7002a02244a183bd07be09dc06a8223010100563e884c910ae13141ba80f5154a082c054808f118e029c00d8079002a2c240da8c3c84170a041e786310f0506d65588c41163e2a946288b6b09922d7c2628b37097a2db45b88c43064e2bac5938b4906ea2cec07a8b11116e250c49e8a7f14ee2b9c5a183bd16622d9c1ef83cf07c60f841a988cf0f0602a415a86230396139421d8c45161e2d6457a8c31071a1a3c59f82e508be1f7206bc1bb034231240d588d518860c9c46c88d30096313c1ba80f5013204ac44b80011132215c3e780d7126e250c49e8941077a311c1ef83cf0a4e0f8c05380a909fe140c03d8085011210bc21a843d08760fb467b8cd11b0635ec61888a70e220e442128c3d021636246c08d790276006c0da81bd154a2ac4628878318821a3c31188cf188a0b9448c845f0cc2197c37141bd9392273c4468c4505ca117c4cb8c50836b29f454989a5036a30ea0a0cc45111a1f4c3e78457133623e461c413b800233446828cd919c616c46668081199e02fc66b8d6f19ba35d46708d6b19ce35946758d5f19e235646808d531a1635346898d471a3634f46918d331a5504ae44d80091b1a23dc6c98d8b00160fc46cb410b81a6005404040d78376068462481ab11aa310c19388d911a6012c627837501ea026461680030002308c61387d310ae1f443e7810b07d226c44d28e5f187602dc09d80a7015201ec0478085118e2a2c0da80130256033414a843509fe15f428a851f0a4e0ad41dd8977051e0e4406b839b188a229c04080c3111a05044c98878836b312403d804d189e0dd407a8079002a30f40da839107760f7c1e683531b7e01b43898c3102d205b43d78c390fce21420dacc4f18921f4c42b87cf114e0fb44ed850318a2142c2938e5100da31140b4888d1872) ((.seq (ReplayFast.packedGroup 6 0x48c62781eb189231344838c51001a312c262836b00a6143427f843b18621c440078909120a22bc027889b112e07040bd8c41158a271c748899f041a08762fe8b9e841b1ebc6eb417b801a312c091836b189e07ac2628c49189a22bc484890718a2014c28684ff087630c40e08711085e0bc40eb85990502241462283231216013c05b808d01e6140c40e8491093217f410687af0f2e1ca41a98c3b02f62694743417b86a630ec6228c2d184e314c120827304ee073c02f82190aaa153c173817b0b261654225847d05f626b423d420d98a203cc21d8c310e22003c0f581c9158a2abc1a988cf18a630ec61c82410d1e2e2c0e5c69f0d7d072662880f3087630c438881eb1136225c4e489c71d423a444cf86a10d1e07241a98c3b134a1a7c62982411715072631582610eee07320e0cc4f1892140c0a1c81d0932254209ac711189a30a4612814280a731246268905188a242447f8907121622bc027800d1896313c26281eb02460dac05b808d18523094029843b18621c440518135027e050e6208ac5122e1ee471e8a1d109504fe61885b518a2313c62480f3016601ec5cf881d0f6a140c35b857d0d1e070209acc4d01461c44624890911fe22bc05580a900f603cc5cf8c410f5e2b1448b87c117ce2122051c06f0d0602a2029c123189231344828c45064622bc0068c4b189e13140f5836b016e13fc289851f00a60ad415b82a1026a1a0c05b800d1896048c1b58c4f03d63124626890718a2131427f851f120a311419188af00a60ad428982b705420a6409a8c470afa242447f890b009e02340a185b503921c4407980b300f62e7c40e87b51c9e028c09f41c9989a30a46128c410e1e2b1448b87b91c7a06aa0a1cc47189a313c27f8513121223fc4578143038f31046268c29184a1c4c562891701da06ae4958652828730c46238c4f09fe144c0b98131022630ec090c9a9093d03b66188a110ea9014e027800d1896048c1b58c4d0fa21f3c447886f0b7216dc0908c30809f313c091843d03d60034625836b189a02dc0468c490fa61f44007804f1862261402988e3115e03b403785d10bb2256c0548b9b058606aa076cc49189a014c45788e3009e30c43888985189e048c21e800d189613140f5836b016e023442b87cf028613fc286851f015202ac03480f301da01ec15a82b71882229c00d82a1158a1ebc0408745109107160208146828731246268053115e238c0278c310e2226140078c4f024610f40068c4b098a07ac1b580b7011a30b40018c23184e215c61e81c5157225bc0e385ad0a1a146c28f8525028602a4055806901e601e415b8c4105420a643ce8013188e0cc448e892b125224b40448c530692213412c81cf02ee0cac1c28592838f0dac27f8c4e838b30f46278c49112e002442b87cf18a213fc24c850d13c202ac03d88a680a7013c6188711130a313c091843d001a312c26281eb06d6313405b808d189206ec4858907120a23fc4848c4509fe0c8c2be850d0a26147c15a82b705420a6462381350d06071c0e28b9f0c6e014a0e2cc310b6a1a0c0068c4b011a31242f987b5103a071432541c7988e313400787d30fa225b44db8484838b31446188711000230a449586110ef61e043e08dfb0383393c61c4135989e07ac0068c4b02460dac62680b7011a312442b87cf015202ac00d806f01e603b403d8c41010222a45cf8ac50e7e02f409a41bb989a312442b87cf03822182027c00d1896313c26281eb0246313405b808d1892215c3e7804f18a2241c0dd81c19b6e22ac6e086550d0617f20ddcc4d1892241c627843d18960dac44b889910c6238c4c786b30e22050c27f41ab86460adc14c88c483430a6462341999bea38140aec65b0bf9050e6268ab9001e0dac286851f015201bc03480f312de0adc62087c11bea19c414c8089020f2474623404f989e048c21e800d189613140f5836b189a02dc0468c49112e226400488570f9e13fc286851f009e263c35987110d6a028c05480ab00de01a407980ed00f60ad415b8c4100360a8456280811092126405e88af114e1d1453289e0817b312442b87cf11521d145cf40a38e22313c0f58001001a312c262812306d613fc28f85130a1a313400780b7011a312461487d30fa2238c3418b7d170a218448288ff1212311419182b70532311c029864b0c221994335888280a7313434188e303d601ec2f980b3187a03cc0298c40809f313c0f58123087a003462584c506d613fc6268c4911be21944c28121009e2ec4430404f989a0034625812306d6312446f81210d06144c2868c4f03d602dc04688ff1212013c03d85f30c6e02cc61e80f318821c4c029cac5122e02f409a404f989a312448488ff001a312c091836b11be048462781eb173e013c038816b02de05cc61d8c3918821f9c56287b1099e2142027c123171a3134624890911fe241434185130a1a003c0068c4b06d602dc0468131025e044c08b8c3b0d1a013c05980f318822b143d884cf1095013e5bc85b1188a0c8c28f850b06d630b40018c23184e3094051810b003201b4009808100a2014c08880bb0bd2013c2e28299170e0afc14781068243144c2868c4f03d602dc0068c4b011a04846244123989a02dc0068c4b011a31243e887cf1886223c46f81b710d616e42db8c3103ce25fc4c48c4f098a0db427f850d0a26) (ReplayFast.packedGroup 6 0x9f217dc9a7134a311c61d8299009a0c1217bc0ab04aa30c40b980f3189a1a14624804f11c20bc4561896d02f62414622890718a2242447f890b001a312c091836b016e02346148c2510ae1f3c120824304d2314c4988929125e311c329829905ee21543d987bd1a2e02a42fe8565115227642ad845f1ba90bde6188c4b0fae1f6461e8c390082117407c814702a60d6409981bf068909566268685015603cc6338c49009e23841788ac312da048c2d8817b120a31141918c8b120e314448488ff12160034625836b193202dc046889b112e000c6138c29184a1f4c42b87d10e1e1eec63b82fb0ca6095406488550fae1f643e18c3d187205c4020845d05ee31c42e2899f18a6316c657892918ba311c62f829918c232046318c6518d231ac6368c6f18e631d463c8c7b18fa31fc6418c87191a324c64d8c9f1946329c6558cb1196a32e465e8cc71992330c6628cbf198232ec65b8cb3195a32a46528ca1193a325464b8c8f192232241c28489065632142a382cd0a810bee5618c4b126624ac4978c4718a60a642688241068a26042d48a0b0b1d0bde22e804102e203cc120875d05020a242b880b31c86393a12acc29184a194c3dd870f01e61a1447080011896023413088071016133c3088c53187613441d980e70b1e166405480b30b6a01ec32540e788ee36c2055cc4d0d0a312402788e105e22b0c4b6817b121223fc09180b7001a0954055870f0f76035a055cac30d0a24146228323120e314448488ff1216312c1b5808d1852309461880ab0e26035c3d987a10f7a30f417b884d01ce194c497866f18a624ac62584d11862023462383b1068a0d541b08357015201640338305026211cc23a833681cf08cc61880ed14221f640a98c39008211746e440ab95861a146258c29184a0a8414f8299188e24a4496892b18a6194c2688713019231141918c4b06d6023461680031846309c06b80ed0f661ef409c82f306ae30f405580a9069201e403b805d01ce004c1fa80cd01860e0c19482e905ce0a3c159c45507e5095658e8c4d0d0a312402788e105e22b0c4b68b730b6200040bd8905188a2cb44838c5116d6242c59f890911fe2c440068c4b02460dac59d8b47016e02345728b39166a1f4c594885716661f4459187cf1642226c44b8c29184a1c4c06b82b30f761ecc3d087bd1a2e0abc14c8af718622c2c2fe8b0f15d62d3459385bd188e10ec57188a9125224b44958b6116ae27244e389d914022dbc5a18653135221ec4d5845f133e2d645af87d9160630ec02585e916a62d3c58b884d04aa2bcc36b86dd0dc2383c3e28b1915f62bbc57e8b67160e2b62159cc4d0d0a312402788e105e22b0c4b681230b6200040bd8905188a0c8c4838c51121223fc485800d18960dac05b808d1136225c6148c2501ae1eec3d087bd1a2e30c44e3845f133e0bdc42687d90dbe194c499892f0cde314c2f484d10b7a0d14159835506be0b9402e80a885ef312c6148c250ce2202c267865318a630ec40684d10766044c1a2835b03990bc60078c4c839330f43478c3082f73134624804f11c2215c3e788ab1b8201ec6f38abf001e25aa029c28104e1013e029804f001a312c62784c503d6048c1b58c4d016e023462488570f9e06ec46f88e302f630c421d81c9187605ac08981310272144c055853b0a010726627843b189a003c625836b03920b7c623831f05320adc28f84fe85bf1f4c3e889a90b92221a0e4c68d001e256416f89a9139105ee6268c4900a606ec471800f009e00346258c4f098a07ac09180b7011a1c440bd8c410d0a2b144b781c918760b7c4d48e8885bf312c1b58c47063e0a641d8834506aa0d840548059060a26b44e441c9989a003c0bd8c41158a014c342896f0e22013c0068c4b189e1314091836b011a072418f8299076201341a28361139221f423c830483933134007817b18822b14029868512de311c4948c5304a63134007817b18822b14029868512de24a44968711189206ec471804f001a312c62784c503d6048c1b580b7011a27244d58c53189e312442b87cf0b1e16642d6853f015505ee3888c4d1892014c0dd88e3009e00346258c4f098a07ac091836b016e023407980a901720d540bd81c91572003c62585d10bb2256c5cd8323049a0a641a283af18a63a1c4e382dd934a265461d8c3902da3712126c7d30fa223120e4cc4d1572312402981bb11c602dc0068c4b011a048c1b58c4f03d603cc054835501721664007804f098a25bc4d089c7049a264c4ca8c3b188a30e411f816d06460104036804d188e24b449489ab0b1e314a0bdcc4d1892014c0dd88e3016e0034625808d02460dac62781eb01e602a4286835503ae16641408711001e013c26288570f9e314427f850308760fb424c88a7187a05ec3428ac50f5e271c12681c91876266411f816d1c8a30e20bdc711189a0d4c4678c3b187205ec1268aaf18a6090413b854f0b26165418789ad093d0936626800f189625bc4e489a9188e0a641d8834482f71a3c388800f0bb2177c4b486b70d7a272439b86ef0dd1014e027800d1896313c26281eb02460dac6268c491136225c6148c25115e241c48288ff1212314402982810a1a13fc21d8c31001e1c440bd806f0bb21a144b186830cee31044e386531d22267c2818353119e207461d85fd0d8a1a3c3ef86e882f7))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0xc04197c8e1061f0ef472f83a10746093e1278c52860306dc21d8a2885fb01c40b981e285e330c402780f5016e0034625808d06ce028c0f580a9079e04e462481ed10ae1f3c098811318760bc46e0839102420e7c1e342f1858631240f688e718860adc14c81218242311a0f5cc4913ae215c3e788eb03cf17cc45441e39892275c02781ed01460034625836701ea02dc04688570f9e078c45388a90722238447580a9079e0eea0f1cc4913ae013c0f6800d18960d9c07a80b7011a215c3e785f701560f3c0f38c530742078c1c888ad11c20ef20f3cc4903da2ab417881eb03cd07b61938ccb11ce310a0f5cc4910ae1f3c47088ff1b81079e1e783bd073e0e8c0eb41e3801a312c027836701ea0e841e341df8746075a0d8cc4b1132002426a877d151627d2051c00d1896013c1b380f5016e023462488570f9e07ac0f181ed03ce077c6278c41186230f404c870f13ae0c9c05181b1114e02ac1e782fd18a60e841de42fd988230c43878aad05fa212c42885df0e82260435b42fd98822ab4618870f1026206402582fd1092177c6f642fd98621c3c3a089810d7d0bc66208c29184a202c09141b183c631040f38c310e1e077c61e81eb189e07b46148c2503622ab4178808502461fa440542f18362013c0068c4b11260bc41cf81d685e3312444981eb189e078c62081b1155a013c1c8800d03da077c61e81e718621c3c0518099064e275c625836701ea02dc04688570f9e0f0c1e783e107ce02ac45488e703ae0a641a282b709aa263451841d78fa61f4462389a3090906c6624804f072200340f581e303da077c61e8c4103ce30c438780a3189e026419389d718960d9c07a808d113200243e987d118a613441d083c307ce0d1414c8c4703ae224c2428981158226ac5188d9b036227d20ebc1df18920034625808d009e03d41b38c3d03d6078c0f68c4103ce30c438780a30722313c04c832718a60e841e184d107ce0d1414c817b03ae1984560884883af00340f18c4103d607b40ef8c3d03ce30c438780a31896013c62983a11892313c04c808d06ce13441c880f5064e0f0c1f38345053205ec56081d1988e31046148c25024638f442480d70ca61fac336891910b209320bdc5d10bce19d44a6824c824731046148c25109621443eb8e72815701ec2f980ae8147313c62489d71882312c44c80091852309442b87cf11c21a145618dc1109602ac517404f801a312c6248899001230a461288570f9e313402788e1014607ac0f181ed03ce077c6208c31187a1a145618e410e1e370442580ab89aa23fc484877d101627d2051c04f001a312c091836b189a023417880ab1882075c0e880a302da36c461d82f7134a26a44d68c53188e13441d782990b1e16a41a240a383a2075c0558c4101e60bc46248c4d02f6242447f804f11c200040068c4b02460dac05b808d1852260455f80a312aa36c417b8273050202a405987bf0b6a01ec325866b0c222e5c3c28a2a85ef090411f8c5304ab269461d41d385320d120e8c00d1896023405b812306d63134624804f11c205ec47f8909120e0bc405581d7188230c40b98abf014603cc4828c450646215c3e7825504e60a04143828d05920d742d180a9016601ec45489d7187a0bdc61d811302623684099843b0312074c0e884d50f5628aa17bcc4b04f6314c26883b3068a39d414c849e84f724a44d28c471d0e0a644bf8983056d095655f8173188a0c8c628889b112e30a46128241048608fc6298c3b125224bc4d28c470ca63a1c4e5829912fe260c22f82b7133e0b1c3628da102361c0a051cc4101e631346148c2512da174433b80a30ca60a041398241048608fc6298c3b134a1bfc3e68a9a83af0bc46268c49009e23842f2871103ae2afc4b641d780e202ac62080f302463124626817b120a3114191890718a223fc0068c4b06d602dc046812b112e226461881d7086610e46c18d7b0e1a1a346c48c39187636040208229047e044c6bc827b04fe0a04143806d1b7e02cc0998049008a311c03d801901f224ac09d8cf683af02ac6208123189a05ec027800d18960dac05b808d03ae08fc3468c3a83af01c462080f31892238442b87cf03ae30f44eb88a900f602cc140827283af30c40388c4101e631244838c51044609ec143812f01f21c3461c40ab8e2602ac12a8c3102e603cc62686851892013c47082f1158625b40bd890718a20034625812306d602dc0468c2d0006308c613885705ee0c046238929125a314c26881d7187a088c13e828106ba168c05983450692164c03c82a11d51075e0068c4b189a1a14624804f11c20bc4561896d0602311c4948c5309a205ec47f8c29184a24244958653011a02dc09180ab04aa30c40b982f705fa03cc1b588570f9e275c73d88a910aa01ec40384cf016630ec0eb811303990c060068c4b011a02dc6268123009e05ec178868518922384561896d01560954618817305ee0bf4079890911fe2414483836b10ae1f3c14c83b1060230f44eb88a900f602cc1aa8345098a1354720430198960ec414c8c3102e603cc628836b011a088c1808c5309a20d141ae827c860331441118c3102e603cc3428c451136225c6148c25125e202c32988550fb230e4020845d01f2267c0a3815102a602a419d8ba31ba90bf60798c49120e31441b587b30f7a30f405482230502) (ReplayFast.packedGroup 6 0x2e0c1aa83cf112226241a283c1077a0abc1c8832518aa2ef2226cc49001a02dc02780a303be313c1e184411896093c262836701ea02343e988570fa21f3c47485ff0c7a18e431d8c43064e0ef41ef85ab0a4e0f9c1b2850303a610ec1f68c47024230c4453885d187637cc1a9804b171e1ddc72a8253090a220444985c71299110662584c506ce03d404687d30fa2237c471895d188602a42cc835503a6311c24289a304a50f0e0068c4b009e093c0ef8c4f098a028c1b380b7011a03d462483c308820e441e383c1064a0e8e4828c44849f0e8c127435b86ce03d41ad843f064e310a220cc4f1892215c3e785db1156140c03d850d016510fe1c88957049e0f1a1e1cc4f18920f3c29380b30a060e7e03d881c849f1f4c3e883a1073e093a1abc0471d490bee2ee86e283c7268c17d41df9892013c0f680a3001a312c1b380f5016e02343e987d103be31440f188e111d6397c0548c47079e0ef41d083a318a6268c24241e3989227540f68399065d077e624804f03da028c0068c4b06ce03d405b808d03be23844758e3906c1077e0f18c49009e07b4051800d18960d9c07a80b7011a0f0c05482810b3202e41aa83cf06c22afc007835705fa28640db843d1392094c0ef89a5186230ec3dd8352887b1c4c34683531875077e625825303be26944d183c71876311c1c88dbf07e3010c5e042539896314c26883a103a6311c09089ab04a630ea1abc1e31892013c0f680a3001a312c1b380f510ae1f3c3d98dc106a60e441ab43c383c6312402781ed01460034625836701ea215c3e787bd0c6e22a445583910d160f1c1d081df18a50d666148c251206244c405430f9882312442b87cf1096214433e86750bfa022448188a685fb312442b87cf1152284c45641e3809e03d405b800d189602341b380a306b202a41e781e3189207b43e988570fa21f3c1878711078631444ea8ab5183e22b445388e10bfa397c1de82fd0cfa1fcc62383a1074621545388c53150e12121e1c30f0e22013c07a80b7001a312c046836701460d6405483cf0b3231240f68361001e0f0c6238121187636c44d589a318a613441d0825384a6163a1e1cc4911c20c3c4c08099009e03d405b800d189602341b380a306b202a41aa81d3098a31241878099009e03d405b800d189602341b380a306b202a41aa81d309aa2afc515435f8fa21f3c2dc898b111e21ba187c04f01ea02dc0068c4b011a0d9c051835901520f3c62481ed0fa61f441af88e1061d0d7e1ac804f01ea02dc0068c4b011a0d9c05180a9079e312442b87cf06be31444ea8c1f11590d7e61883cf06aa166414081ed18960d8455f800f06be260c0db843b145613540e98c47024230ec1a986850e2627244d589a30362314c3e083a10482163a1afcc31079e0b0c09c81ed03aa30ec090839f07060f1c4bf8391071a217a1aec9030111077e1cf81de86b33124475804f03da028c000800d18960d9c07a80b7011a22640048c2910ae1f3c1ac835d013216d41af832f13aa31441b083cf07ce02cc03d88ab07221a2c340864b13022b0451584d50f0a27d40e986110cd6075a1afc35d0b6a0d6462488eb009e0034625889900122e545c0871113022afc0078ded1b6228ac1af804a874f013418dc31b06090e6e4408c468733312442b87cf13aa241c456435d86b2312447581e3187a013c0f680a3001a312c1b380f5016e023442b87cf18620d7419789d513b231441b083cf07ce395c03d88ab07221a2c34083970e26260c56081b7145613540e98c4710ba271c4e48e9103623a0442541d3873e074a1cbc3e107aa30c43e887cf03aa30ec0908383112216dc4bf886e8707392462143618fa61f443e783bb077a39441c8839f07463114623885910ee172c441435d98620d6462488eb0146013c07a800d1896023444c8009172a1a0c1ad8c4306ba30ec0b5811306c2110455f8a2b09aa27d41c18ba1047e0d4c14681cc870731043898e89036239521b0cc431862312402781ed01460034625836701ea02dc42b87cf026204e41ea82c71cae0adc03d829911560e444ab83c703ae0e84629435d809e3124475835b18862e54618835903da00346258367016e22640048abf001e0484346839f05320d7415b8983145627241afc4d5134a27d21aec00d1896013c1b380f51892215c3e782c307c2395c21f83c686b71f443e78bad0b6e223c4354359989223ac02781ed001a312c1b380f5011a13145e28b9706b230c404c85b51bda012c090839f05320ef41f38344865f03d462488570f9e22a4456807b07220cbc0594359801a312c2628c49009e07b4051836701ea215c3e7835913b2286c0db843b0a12143429386291cad0d660068c4b009e0d9c07a8c4910ae1f3c45488ad00f60e4472b832f879e0eea0f1c1e3009e03d405b800d189602341b380a303d602a41e78281189207b442b87cf065e37041c8835306af0f1c61d839f02410cbe0f1804f016e003462580a303d6312447082fd81ea02341b380a905020d4c72f82f1824230ea0f1c04f01ea02dc0068c4b011a0d9c05181eb01520f3c62481ed0fa61f44178870f03c62604560832f05f90cde4d18c5285fb31244eb81ed10ae1f3c6e08a290722301c1dd42f198620bf4178804f01ea02dc0068c4b011a0d9c05181eb01520f3c62489d703da1f4c3e88ac11306))) ((.seq (ReplayFast.packedGroup 6 0x30a4612847b10162f5c1b1824f01ee302c0ed83c707be15ec13e855d05ee302454d463d98a611ec1c3c363087d039e0068c2b03d630f462488eb189a003c3418399157e14044b6896b1cfa3144449890b1212311419180e713061b7c62081db044608fc13b85710b461d744ec84990eaa28cc3d587bf186205cc31e838715123a444e8463d801e2264004863d18a51d76628855b1c9e3a4461c870d138d08fe120823f05ee314c61d868d1d0d1d564ec849914510e1e55f800f1852309423d8931125224bc623865305320e1c61d868d134a272237bc7bf18611b7e4c18c4d157e30ac34188eb001e25ac484896d1126314473e85011136225c44c8c29184a1c4c3de8e89138e3a444cf870318a61b7c61d84770eba26bc6188921125610ec3298a2b0fb206c442a46df98561ef444988eb1852309426788550fb21b7c329866b0dd619142da88a5060230c2073cc2b11d631342808683157e003c73e8c45064625ac484896d1126314461e80e700e21ca4620816d02e205cc61d8c39186216d44c087bf0dbb3a746d88ded0d6e1bdc36e85e88e5301c455f8c2b0d061ef406b816d02e230ec61c87030769039e61e8c2b189a1a0c55f800f1cfa3114475896b1216314428080e71d22115422c845d18721c344e589c71d3a30c40ee80330e52310411182f704f20a1c2b8847103aa1d1624a8c3b0abe26942968c528e531c3461588eb189a14043418abf001e39f4622832312d624244b688930f7a127c3818c53076a30ec23b875e8e0730a4612892f101603be32987d910a9039e61e8c4d157e30ac34188eb001e25ac484890b18a239f44b68501113200240738c4103b6088c0778c53048209e414385710b46156c2ae89d909321254250852f08e228a451987ab0c7b134c4fa89271242163c5058c4688e330b40018c23184e260461880331b4200ac08b81191b3903be6288c410446076c6158c4d0a0200046228323157e1a0c007896b12da224c44c8c29184a30bc6dc847b126224a44978c470ca60a641c38c3b0d1a20a44d2825701de36c438187ab0e890e1e0648c4718a2310411181db185a000c11f804d04f20c642b883050612156c2ae847308e211ac1c38495094229042a0c5410a920fca077cc511882088c0ed8c2b0a022afc341800f0d1a20a44d282571b621ca4618823f006609e414381d481cf30f46268abf18561a0c475800f12d62424485896d1126314473e8501185a000c6118c270e261ef406b849f03b61d2c62982410eaa30ec3af80e708de30c401981d5050e15a413e855b0aba03a4077863c8ebf30ec6268abf18561a0c475800f12d624243de896d11261c4c06b8c53048214043ae8c310066044c0ea828702ce399c13e475d989a2afc615868311d6003c4b589090f7a25b4449871301ae226c0008899185216d44c08db10c8218fc4d780930cd62294490861117d628a23aacabf18561ef4341871301ae30f428081db0e96314c1208c51093e3114191800f1136225c2678855076a2004376899f0512054c74e875d00c20cea1dac71318561a0c267885518a604841da80d70482076c280800f185230943ec8653124a19ac495866f189619042688299006a16d44b980591bfa11d44e586d508e61bfa3a5cc51157e127c389800f1136225c6148c25125e202c32988550fb21bb44cf81531d3a30c4019833a8e8b151c61842578d1a311444d88970d8a1b2c61c899f0082274c0a5898102a630c401982568e5330ec615800118521bfc38185cf0c82024c3c086108ddf05b40b88173187630e461884cf0b6a260474e88550db61ada376cc4518a2003c44d8897187211740208147133e03e474e8c308dc31ee462987d310ae21244298a4b04b223f41d6858e8c3f1f4c3e7861e8daf1a042f88c4f185230943e988570fa20d9427e850518960dc425e84c918ae314c4648aa70a9a19fc30e86bd8112384a35dc6c50fa90d661ac8aa710a91ad65538e108d67313c0068c2b1892050c1ab84fc8d53156c2b6819e8d4f2d9c29a8b648d43016c03383ab01ca0f4c1df46398c72156a332c3a508f9198e6288c2d0006308c613855b0aba18f62508e8a8c7315b40ce4637985a000c6138857068a0d2414f8e2106550e861b183a1078918c661886a10d71187e30f8c448c5330a461288570fa2312c2a689e30ca624dc466461f90e6177443c45a9985615344a2866b188e190414c8555806a16dc15b454d90ae1f44625860511a1151e08d86a886a30e4442b87d1183e0efc1a88c4b13c614e655088cc8a6f1f4c3e78c45111621e2295cc310b6a14a608286b68a2b133c61d45019886223c0ef44d59862114e51485b5114a18fa0efc7d10f9e077a1abc45318550d0e6238c2d0006308c613885706860c141c283570655130e2da8e331b6912de33580930f7a2b0c34180011852035c71f891b0ef6184224fc223046608bc424870b1871050e62781431891123661886bb0d6e1e04344804a88fb1214623447b96ea312a229c1e103ca07a461e8c41186216d46f04451923e24bc40580891099113651b84c518951106497865287870e0c62341df91f6310a05bc9c71392264c4ca89a5188a30e47428c3a814705bc097408d9392013e4d18c46801b312400680b7009e028c0ef8c4f07861104625824f098a0d9c07a808d0fa61f3c22680a911ea) ((.seq (ReplayFast.packedGroup 6 0x391a36fcc2b0d021ef4560849f072203dc38981ed11d614540db863d07720f7c1df83bb049e0dc46258a2914562a8445289e30c7e314c2f185cf0dbb0e94126463d9d22273a28ac6810f7a2b0424f81db01ee215c3e8897f1302310c618823f0066312c20d828707be132c261c3bf154230ec466812113c60e94629441b83b603dc13e8241083511d66158681187a1ef45608c51093e0e440ed871311d612dc0b9847513060c043aa88a50ab618fc2b885e30772272225bcc2b0d0230f43de8ac118a2127c38988eb0e9511d634087bd1582314424f839103da23ac23a81b70eaa1d7c740855b06c615c420d44758d021ef45608c51093e0e4407b81ed11d6215c3e8897f1302310c3af8c53047e312c4f188cd08360f7c550441b98a6312c4f181db01ee1ef43408ac10e260ee413e824310aa1984158c6290f862a7a11fcc310066076c07b81b186c60e5c1dd416781ce003461581eb187a3124475800f07322afc2808c5102ce260c0d88e91138e274403887130d1a1c443868c41187630c461c81db04460ee4089803301f2341a0d8c00d18563124475839901ce07ac42b87cf0362310411f88ad115617d415881730dee1b72158c9d9187a3144620822303b603dc615863d1b4a09c43df838d051630c46228537033a266407c8c38847f003461581eb187a3124475839918a206c4620822303b6039c07b81671306140455f81ed10ae1f443e7839112ae08fc13b83df0ae2156c4ec8755115218741c384748363059c4c1800d18563124475839918a22afc341800f01ce07ac61e88990012215c3e787130f7a127c1588975115617c40d88be9180e106c7448a2b0dde3014544891b13e906c661587bd0e26260c2808abf0d061f0425b80d70c82246c2da8c31087628ac0d88e8888370edc3898abf01ee301c0ed823f1d1228ac13e8c03180a2a242d1858f18a50ac661588eb157e31444c187bd0eaa1a0c24f87130a0207b46148c2510ae1f441c8890912ae241447f855b188a3a242ba857b0836017c03386ef05ca1f0471e82b10ca610fc33384759196312a20dcc2b11d62afc62887bd0eaa1a0c24f83910ab615c447f895712121c4c280800f03da226c44c8c29184a1b7c62983b90f8238f426786531876199c33684770c8a09344d788a5183628a21dcc1db0985059e0068c2b189223ac1cc8c510a022afc00780e703d630f41dc8e9102ce31040ed822308ea14dc1c6841a88eb3144620822303b63a4455f800f07222414622841b88aa116422e8c390e1a271c74e89cb18620bdc0b9841b04ed059e0068c2b189223ac1cc8c5107723a442808abf0d06003c07381ed03d630f442b87cf0e261ef44e38e9d1396127c4bf8c3103ba00cc0b38975115614dc2f8838d08aa116423a81730836130a23ac3b70e261f0406b8a93123624746298c4b188e09641b184d108ea0e0c2d2858e82cf003c6288e910e263a746188abf1396271c3de88eb0a021a0c1c8890912ae241447f8c4508aa11640b386ef02d614543e04167986200cc0ee8c51157e127c389800f1852309420d84c30f8238f45eb84cf0ca6314c61d866d103e132c0898477049a059c73244c381ee0bdc13e441b986200cc0ee8c51050e15c4265874508e10ee60068c2b189223ac1cc8c510a022afc341800f01ce07b40f58c3d10ae1f3c2618c4101ee076c111841b12ea22b445583b70bea1b743df8a19186208fc0b9803304ee369414383df07720e340978bc1188a03e42e08c388dbb31046158683001e18f4038816d02e205cc61d8c39186216d44c086dc8c7b276455f800f185623ac3418975076e30f46288c410446076c07b81ed112e16c41388da505160f7c1dc838d033a2f0462285d70b82190461c868701f2123424ac9811861106e61e8c511882088c0ed80f7185623ac28081ed185a000c6118c2707221ca43df8c3102e600cc138828707be15c4015812f0262156c2ae841b022e046424a801307ea0fcc297863c8e530e4461e8c511882088c0ed8c2b11d6140455f86830e5201c40b9874b986216d44c0863f0eaa1adc2fa81050c711ca61c88c511882088c0ed80f7157e07b4138875f07be18f2261c00d18563124475839918a22afc341800f01ce07b40f58c3d000216c461488570f9e1c4c3de849f0eee25d445688ab13b217d42f887af17d21d2c39481730ca2246c2618c308f5f30ac3de8c510a021a0c25b80d70c82246c48e80350bae16dc6258c4717360d8c1c1838d0ae6156a3a5cabf001e30ac4758683187a1ddc4ba8c510f7a127c3d78c53123e1d2a3d7cc3d03b603dc6288c2b11d6140455f8683112e16c43af8241071a09f46228b9b050e0a2c2b885c10bae068c0ce856118721a1c320817701f2040c297847109191d2e0ed8be9157e003c615868312ea1ef4280800118521f4c3e78923125e1d2c5fb88770bae38cc320477798561ef43898abf0d0623ac6148c25121223fc3bb86ef0f8238f426786531876199c0b586410f0b16d461846ef8f7a1c4c55f8683001e1bba3bbc8ff12ae24241c88c2b0d06314455f87bd093e1c4c4758501001e07b46148c250dbe314c3af87c11c7a096426786531876199c3368641049a00d42da8473009a30c40ee81131c6207523afcc5101ee076c120827d050e15c42ad855d092a12843aa852f08e11b7e3898c51157e) (ReplayFast.packedGroup 6 0x1c4c560800d18561ef434081af109238fc0b38c4901ce07b44758c29184a0e4433080db12061ad404480d7099e314c333866d103e30ec32085e303be0934239842710da312a06dc7131582003461587bd0d0206bc42486611c7a38fc0b380e703d630f462488eb039e11d4624800d185607ac073816715821c4c0d78e3f0f7a1a0471e88490cc2073c0d6806700be30f4628849f072207b44758c2d0006308c6138c29184a215c3e887cf130208fc6188c4b0c5207740b5870713d2279c4368c53187627fc3298259024222a444983a50bea232c1df80930b560f741e883db039a1a842c980db0252046474584a10339073e6288c2b0f7a1a045608713187a23ac4c1830108ee073a180c983185623ac748863d138e178c31f8641114a1dec1808c310d72134637a804a835b1c4c560800d18561ef434081af1092198471e8e3f02ce039c0f58c3d189223ac0d6847588ea11de0f081dd09a911d661588eb187a2b0462887bd0eaa06dc340849f07221c4c0f68c2d0006308c6138c29184a215c3e881cf1d2218f41cb8c5304b2106c2138c4b0e0e27a44f3886d1072194c090890111260e9462288cb0b1e116404985af0b4216ac4e381cd0abe0efc2f18631023203ac0788e8a884f314c12783a109a2364220dc9ad08ee30ea1cbc1b70c522a2c1b181b11456149c2628508839f30ac4758c3d158231443de8755036e1a0424f839103da30b40018c23184e30a461288570fa212dc2ad856f0aea15ec2d781b1189618a438389e913ce21b4629865304b224044498839188a232c0908093074a07340e783bf0b26045c0ba80eb01e23a4a0d8c363049e0f120d6cb4b001a30ac0f58ac10f7a1a0438981af1c7a21243308c3d18a2127c4008b1516d631240738391167e38fc58e8b1302ce2d240f68b0b11d62cf45b88ae9166a00246148c2510ae1f443e78c2f12fe26045938c4315ee30c40ee8033047e2cdc62586290e0e27a44f3886d16de314c4ff8a0d16ba2c3c39286530d4e09645ad88a916c22c1c4808893163220e42fa8b2d188a232c0908ae101260e945728ddf160206c422e8e9115fa0e5c097859d035a164c2a5819c872f2d5c5a88b450fa62ca442b8b330fa22c8c3e78b2102022bbc0ec89cb05be1bd43788b3115e62bec56e41d996a2177442e89b916622d541cb41b198a208fc3148c53189621b438389e704b220e409083a50fa2215c6148c250ca6224c465809313d225fc6218981186200cc0ee8c2d0006308c61381b101d603c40ec8da1025e046407f86631d1616bc2c941d998a615a42ce81d90cc6163c21381cc872f1f4c594885716661f4459187cf164203e40808afd15de1b9c56686c715f108fe4bf8c43130230c401981dd06c6093c1cb83c4836325fc6218981186200cc0ee8c511852309442b87d10362312c314870713d2279c4368c530ca6096444988391196048404983a5077e15ec1ee83d50ab6073c0c5812e836330c401981dd036106be0068c2b0f7a1a04560816701ce07ac61e8c4911d6225c2d887d310ae1f3c0ed841b115a22ac4ea89d90bea17c4628849f048608fc4c181ae848730ac3408c3d0f7a2b04628849f01ee1c4c0b6817102e630ec61c8c310b6a260435b8105033a0f6c12183b9871a0ac662289990c3d090e618898102423144560871303da12dc1df863d074a2694629423f98561a0461e87bd15822754628849f13b2106c0ed81ed11d6225c2d887d30f9e08fc0d7c243071a311430f888d1d22266443b8c390d0e010c2eb8641035e1232121cc2b11d606dc3408c3d0f7a2b04628849f01ee1c4c0f6824307be15c41df83bb0ab6093c1b88e910c7a312c51589c713c6222462983a5188d090e61588eb036e1a0461e87bd1582314424f81db01ee1c4c0f6827d07720904121863d18a6215425b86391d0203e41b18c390fb218a211fc681187a1ef4560849f03b61f4c3e7897f130227fc6218c31047e0e34622861f111a3a444cc88771872010c0d7c0f9028e06bc0ce423f986200cc34087bd1582127c0ed80f710ae1f4411f8c4b119a0ac414383df09960efc61d83a902410ac60ed80f70f7a1a04560871304fa0ee4120824318a60ac442a441b98561ef43408ac10e2630f447588970b6211d44ea89031226182c20d8983060228a46188beb0b6a37cc35b851580961454343460b82da05c461d8c390a2b133c73c441b93aa076c07b8c2b0f7a1a04560871311d622640048515036e28a451a837117d6304460f83df0a4e0f7420d85090fea087c134818706b230e40e789f5132a027c30545159226240c4ea839103b603dc61587bd0d022b0438981ed11d630a4612897f130214546218c31006616a420d87f5043e0d6442a8c3918a6133c4ca8bff14e6311c3e48e0f10ba194c336824c8b5325fc6218981186200cc1c881ed050e0f7c2658351077e30ec62983a50241106e48181db01ee30ac3de868115821c4c0f688eb077209f420d824104860d8c6298855183e295c04483e10b522a6a23ac391187a076c07b8c2b0f7a1a04560871303da23ac628849f08ea3a4437b86df130606dc31e89c70772178c1ef863f077622941b88a288def30ac3408c3d0f7a2b0424f839101ee1c4c0f688eb02da05cc61d8c31024202642da89810d6e18fc3aa863d020a17d445289a5033a28a462983db06e2))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x6b60338e0d0d6505fe07388db01ee0e446288c3d044626243898c4f112e226400488570fa2003c280844d12ca255c5f48bf30a0a263c2be85190a4e1ee45e9855b033a0e1c7488bcd189623344e586c113f2269402541679892003461580670d02039c6f08b9f0be230f44c48c4d1216241447f80db1889039e4c48897113216dc2da898e81b731440068c2b00ce050c6248681189e0d5c626844d0a0a15f47278c390a020c8c28c85130b5a2b1400789170e2630b40018c23184e088c2ad8e9108aa11644e582f701b61ec43dc8b9f186217d40b980330262068c015851081b72b1461586810e26226c44c870318a60ed420d89af125a163a033c00d1856312442b87cf11d607ac61e80e702ce019c62080f703b605fc4ea8ab5115a22a406d81ad07be10f40ec821f187226540ee87bf186205cc13982f7139d077662080f706a630ec090843d185623ac0db8391156a275451a8a2906e213240ee8c5304820e946cd89ad139d077655a89a5139d076621e8c4104ee09c412082f702e2314c30a8c38835b23ac0db8391156a27540f688570fa20d4460f81b1077e314c1b88c4b075a28a40cfc61d1195036e4898391156a275462081db01ee07b4475897f1302260c2d480db188630c41a98173006630ec13882730242087c11282411872314c4ca835114e60f8451c862906c60e0a0bfc00d185607ac61e80671882076c07380f702ce31240f688eb10ae1f443e78c51044605fc45688ab13b217d42f8819f036e06b40b9827105160f7c2b8819d01f2040461c870d05620e340d883bf0ab6312c74881af0bba37543ae8c5313fa0eb446641af8dc63a6c40241ad987a3104628822303b6225c2d88c310b6a1c443df86b70d0e0414158819d071a0a2c2b6855b04ee090417b8c53155218f20cfc9d9187a3104628822303b603dc4bf89811306310c6188173006609c47168287051603fc07c81a3187205dc1588471071a11546d2417f801a30ac0f58c3d00ce3104628822303b6039c07b8167189207b447588570fa20e4406d81b702fe30c40b98271051a0f7c0d883bf18962a8446688cb13ce27a44f1809318a609040d6417f801a30ac62488eb03d630f407381ed02ce019c628839101b606dc620822303b603dc42b87d10b6a1c443df817f1552314c1208277051a0f7c0d883bf18960e941d68121119a232c61d89e713d2024c02581cd0226373a0bfc00d1856312447581eb187a039c0f6816700ce31441c880db036e310411181db01ee1d540cf85e50bc21c44386863f186230e407c817e833f31240068c2b11d607ac61e80e703da059c0338c510722036c3aa81b71882088c0ed80f710ae1f440cf817304e20a341ef857103620efc1dd855b18960dc431e8aa114560bdc46589e713d2278c0498c53035b07341d2811305e1067e0068c2b189223ac0db80e7072207ac61e80671882076c07b816703da000461488570f9e30c42da86b71bda04140bf88a90c7e190c345867301261e041df83bb0c22012c1b88121074a0e54515417f872223ac2fa88a5033a28a41ed83710775036e620822303b603dc42b87d112fe26044c1823f188630c46258173006609c414383df03aa130a033c16701ce003461581eb187a312447588570f9e1c4c56086810f7a06bc71f88491c7a036c45688ab13aa27642fa85f118a2127c40082b1071a019c4c181d90ab606b42b681dd02fe14ac0cf41d9930606dc6288c2b113600040048c29184a1f4c42b8e910c7a271c2f186410126199c3bd86110ca613446e7843b14562a2c4608c53039f23f40dcc535148d019e62488570f9e003461588eb01b622b44ea8c5101ce07ac56087bd0d021c4c0d78e3d109222ac2f88c3d093e2004158838d0bea276471f816703da2ba459a8067037207840ee817f145630c43be85b50d6e04146f686a900961bd431e41b998a20ac41c68c2b0d0230f43de8ac1093e1c4c0f688eb113622640d68e910c7a116422e89c7072e17742f1885d18a6190462382590836199c1d289af0dea1bc43738dcf020206742cf83db0252163c25e8a2a835b30ac47581b70d0230f43de8ac118a2127c0f688570fa2156c31c84b70af616bc07f81b1189618a44368c53025228ac4668371075a0f12094cc5304b230b40018c23184e1df4269883902420e941df858f0b2603ac07887b680cf314456087bd0d021c4c71e8849187a127c40082b1071a27fc50d8b61187a260461881dd16be2bdc4bf8b2716962b043de86810e2638f44248c51093e200458a8ae116b22dac5a08e3f163a2c4c5a48b0b167a2dc40048c2910ae1f44617823f166e312c31488cd119221b45b78c53075a035c049877b0c361a9c12c8b43126a2b945878725163220e45988b070252019c0b7816b077e2bf4580857b07b6156c0ce8e91035904a6629825916322d0c62886a716de25fc6218981186200cc61e81dd15ee2c9c5a58b1515c22d645b58b4116922c2c5b881291d22187c22e8afd1c5a04040d68b010de61bec37385dd139506b65ab8b51035a272c4468b2d03b106b63e98b2910ae2ccc3e88b230f9e2c844dc841b0dea1bc437c85e916a62bcc57d85c1165a2b2a094cc5312fe310c4c08c31006630f40ee8c51185a000c6118c270ab618e42b4856d0af616bc07f8da103460efc08c81b901d603c4745859281b7) ((.seq (ReplayFast.packedGroup 6 0x242448288ff188a0c8c0bf8223043208ac114822d187a17cc45481170f321cec3da8c3102e600cc21d85050a3a16b4289851f0a4a04c42658119023630ec09081b312da2abc62989f9048209cc07481dd06d20a641d782bf1cd2164a0eec8570fa2233462541b398760484626844d18561a0c0ed81b318960ec41b4829907060d142db87fb0c8d06ce61d8c390e1a31346148c251b72249c4928c530ca609043628e750dd2172c380411798721c3461e8c4518a230ac0ed8c4f1882079461680031846309c0048c29184a30bc31f8645006a175c2da8c3102e610ec282851d0afa144c290812f0262132c34a811718761d4c37486e30ede1b1474886530e42158c06381b31d2609ca0bfcc4f189a11340078c51188207940bf85030a3a15f413b8e4f0ab6090417b8c391d22314c557870d139506fe7488c4d001e272a0bfcc4f189a113462081e506d20b0462585051b7214746078c5281b7019c627800d1856312434080db120e24544868c4d188a0c940bf88ef11b223a42ff8c4b188606c429383e7022638ac1b281e103de30f43f58df682ff312406d8907189a243462283251576244c48189151166003461586810e26019c6278c29184a215c3e7835703b622a41b885f50be605fc0df879f0f721874618803308760774289852701da0f140d886530a9a07520eecc4f10ae1f4427f83650992232462541bf98562aec34087131bee212c53380890cce19042f180e7138d05fe61e8907189a313c1b88c2b0d020d5c4868c45064a245407b83bb07be149c1ea817f0f7230c40b98033087604c409784ff09fa06fc0c88e5282ff241c6268c4f06e224346228325122a03dc1dd852718561a041ab8913120605fc0e6843b1c5613fc62584bd0992314c38387db06b107366158681112e16c461885b51b6a1ae435b87810a2905fe4838c4d121a3114192891501ee0eec2938c2b0d02313c1ab89031312039c71584ff0c82312c25e860518a602241ac40db801a30ac340871300ce313c6248c29184a1f4c3e880db11de236447488e30bfe312c6218c4d049e13141c88327078a16ac29383e7022613fc71581e103d207bc61e8c310b6a192404981d3026a311c72a885310ba094c44084850cde224c73d4135800230a43bd86670c21044e6278c4b098a30ac3408713131210ec61885b50f721ae432487810096024c0e9812081b731440068c2b0d02019c6278c4910ae1f441ab814303b6036c1c8832706e204d40898ab118a612f42818527078a06c40ea83ad0253312c30388ca8227036c6288113026a05fc07b800d1856076c0338c4f06e231241c881430d021c4c6148c25025237842f987b10b6a1914424884b1862199c3f687e7087639ec61c86b3120215f462281c788ba156a094c0db18a2044c09a817f01ee003461581db00ce313c1b8832718920e440a1868106ae215c3e88c3d173e17d42f881290f3e1ee430e8c31087625f429383c5036207540d6c8d1189504a661e8c2b03b6313c1b8832718a21a043898e3d1096127c0d6843b12fa15f42d685190a4e156c0ce81b10c7a105c625870710da2a2c09441ad98561a0461e8c51093e1c4c2d88c310b6a36d435c86b70ef61344082863d0c7105fe0068c2b03b6019c6278371064e31241c881430d020d5c38988570fa206b41dd843b0a4e30c428185b50f72131425e84c90c7e312c62988cd0be22ac444980ee826b003461581db00ce313c06d8371022631440a18c490d020d5c3898c29184a11344b2890912ae23fc2818513026a05fc2f987b10c8a048c42486671cf505fe0068c2b03b631243408c4f06ae1c4c6148c25173e17d40b38c31006610ec26581de82cf30ac2da81dc826b30ac0ed8c4f06e21a041ab844d0a06149c2be8905188a255c4b2800f064e0e44628871310ae1f4407b8be9087e0f1c4e4875d189623340ea8a8b044608e44658c3d10aa18946f040db8226003461581db18a2019c0a18c490d02313c1ab8713185230943e887cf189a245c007844d1216242448288ff158a311419180ef006610ec28285130a3e036c09a80d701da071c3d88653188e2e7c4928633189621bc1b4838281b7019c6278c4d089a00346158c510286312434083570a0a144c2be8ac5122e1c4c6148c2501b630f47278de10be61ec461c85b50c8a1f9c265866b10aa30ec404865281df30ac34088970b6230a46128c310b6a1ee46d78dcf0d6e19043c0804b0d0e19ac26780ee8227003461581db18a2019c0a18c490d02313c1ab871310ae1f444c480e71bc230f45cf85f502ce0e4446d83710d66144c28c851b0a4e05fc0d683c50362018407b8c4b1b9a0754558894311a22334049861d0992395424f88191042067461d804b039a132c08981050d8107566258c4f1132002442b87d118a60eb425e89f9119905fe61585f10bea1a040738de11312076c62783570e2630a4612896512ae23fc0bf81dd186200cc0ea81df81da30ec32984cf018e170c3e0861d0cf1077661586810e2616c46148c250f7236d43e08e3d0cce194a0b3cc49001a30ac033868101ce37845cf85f11312076c6288143189e0d5c38980010b6222646148c25185e313448b8167001e113448288ff158a04d428280d71862144c3cf803303aa03b461d8653099e170c375884d0086171436985470e09076e621889103bd) (ReplayFast.packedGroup 6 0x40c25e84c918a6232433f861d01ad040e62581db189e045c1b883270be217d462086811132002442b87d102061e7c30e88c911a227e2081cc41157630f43898c2d0006308c61387d31bee212c06b87f50fe2298c065867f127224d40ce81a31872187c62983bd078a311c081817502ee0e3c12c80eb0186164c2c783fb089211b41f9404b989630ac42b87d1033e012a077cc2b03b6313c1b88327187a3104340824f098a06c41de8061023630c421d80ee8237310455d8c2b0d021c4c2da87b90c82212c02588c30ef6046a077cc4115761c4c61884cb014630ec61c89950fe20ac4426838d1032133c40d8a6f18a628ec2c9404b98822aec61e8c2b0d021c4c44b85b1185230943e988571bee38f442587f50fe229440ce8c390d0e23f407c8653039a133c618881101ce012c36040ed9856076c627811706e217c42fa8c41157630f434083570e2630a4612800f089a25d407781e51896249448d81670ca630c401980ec81df31043898c2b0d022aec007897503aa314c627844d022e076c4c4843b1d12271c61880ef0836298c37041e598822aec6158681001e25d40ed83270e2607943dc8633186200cc26580ed187604841c18c1703de001c0518c39132a1fc453740a381f2028a10cc121136626b429b82d7061507be62085b1185230942678653109a1bac3f88a6300861714609853683cb0c9c6158c410d02035c48e8c47053207bc2aa864083ab31046148c2508a105fe06d8067189e00346158c49185230943e988570fa21f3c0f281d51b82076c43085db115605fc61e85f1022e03dc1938371043208fc28e852706a60ef461d824f0242312c1d483a51196314c3028aa50cfe26943298a3910522a6a11fc1db189e225c2d888570fa2140c27e84c5097a13244c4843b1896314c61888c90b6a1c4430e848d0c0e373c343804b134a185210ccc2b03b6313c1b880f703ca003c341844d157225d428183b70a3a16b428f852506a610f461d823f18a6248c4d28c4b043226244d042199246313c0f280f706a630ec090844d18561a0c0ed8371064e2264004829903de155432082190ec227da11fc353187610f41208e7504ee06cc4e5421981ee0d4c61d812115720c9c6148c25123e24bc4d28653147220a454f8c1904820e0c031827283df024c46181d2822f3134341811683ab019c62781e501b600346158c4910ae1f3c47788d911d2238c2ff8c4b18863134453824f098a03dc19383ed077a149c281417f801a30ac340871300ce313c0f280db1892215c3e78dc103b621842ed88ab187a2aec2f8811701ee0c9c1b8817f03b2144c29383bd049e07540f78bf10431075662588570fa21e7c30e88d103a908666158681022e093c55d81db0e26313c0f281ef186205cc019812f099603e461d8c3902421fc41d2869d18a507be6258c2b0d0230a461287d30b6a36cc32081d50c0a19fc35e41d9989e0dc461585f10a061b5c26284bd0992262421d8c4b18a6077449b80ee82ff30ac0ed8c4f06e22aec61e86810e26079444b85b1001e11344ba85030b5a144c28f817f131210ec4e38c31132a16d43dc86870d6d05fe61581db17e6313c226800f06e22aec38981e5112e22640ec87b91862263c0b98033025e271c07c817e83b30edc55d8c2b0d021c4c6148c2503b2312c4918921124a246c6298c470112194c12088550b1e20242398c3a83b330ac0ed8bf317d20c9c3408bfb0236190401a85b50706132c178411b800230a40498dd8822f36dc62640db80ce313c5b18b71001a30ac5748c49166a1f4c594885716661f4459187cf1642036c58f8c4103ca2c4408b88ef11b223a447185ff113e2cec59c8c4b164e310c5a48c4d15c62d6c12784c5072203dc1938b43078a2d7459f83df0a4e0f9c1a9843d1c56140c5808c3b131210ec090811b169a2bd46188b5703a62d542da87fb15ce04645b48c51121a07644d08b2d0bce177442e864916621ed43d28b0b187a2c3c10f8225030e2bf461c8b17160a265430a8b51139e1b943718b6f18a6293436386ad04822d9c57c8af316322b2a08ccc310b6a310424c88cf187a30e434787b50d6d045e0338c4f01b631040f2800d18563124616800310ae1f3c0ed8117120e22cc48a890d122631344548c4501ee0c9c1b885f3183e30f41ef85ab0a4e0f8c1a98c3b0242046c08c8aa514c229745268c53048212f41d2827704e6140c27f8d9b0b26085c10f805f093a124c217844907e611942a484630a86077e16582e68233313c62081e506a630ec21e8119131207644e781b3843e05fe4ca8c388237048462680f705ee26b44d28c53097a37aa08ccc4f03ca13fc71584bd0992312c6298707134a28e44148a9e822f003461581db00ce313c06d8c4103ca31246288143022e0e4407b832706e204641dd83df0a4e0d4c467843d0a0613f461d8c39098a12f426489890876314c0ee8c31134a224c2da86231232195c2f88daf173d04660ed8c4f06e20c9c62080f7072231440f28899001230a461288570fa211344b2890912ae23fc281851d0afa149c1a988cf087a10fc61d8c391896077409088cb0c0e18144fc8e470ca62694362882915361bfc3e18a410b96158c74886e4822f0034615806718a2050c0ed8c4f01b631040f28c49185a000c6118899184e002442b87cf189a003c341844d1216))))) ((.seq (ReplayFast.packedGroup 6 0x215c3e7843c8c73311c42e800d187e31043d087130fa61f440f089a30ba22202319c7171ce518c6739858b912a224c54e4301989e30ac01783011891155e1d08c4f189a13740068c3f1892076c0bf82590a4e141c40e81a712a1096612c8c4c8743313c6268c49074223644748c4b188606c42938d0e8743313c62684dd001a30fc0ed817f09fe149c12cc3a104b20f02271c6810f3e204c72a44dd801a30fc62488ef03b60dc41b1819f189d129661d8493848e163a247cc4d18560de401780f7001a30fc62483bb077a093c62588d518860adc15a82171896313c0068c3f18920a04286827104e613fc27e85570b1627cc21483ed091e106425284e309ad0dfe6188c4f189204e428680a309fa25f461c83ed1c46314206ccc4f189a30ac1bc802f01ee03641ef83cf0a4e09c4053819309f903666268c2b06f200bc07b800d187e31241dd83bd049e312c46a8c43056e036410bc0a70152183c07040d998960dfc6278c3f1846309c140850d04e209cc27f84fd01b2085c071858b085227cc24980c309ba135a070c00d189230b40018c23184e093c62588d518860adc15a801b00460384314c01301360252312cc4d18560de40178c4910ae1f3c45888d7114e312c03d824f1cba029a30ec50d014d184e6268c4910ae1f3c47585ff11de236462788a718960fb41278e1909f918460338129075a314a305caa913ca28c2010c01901aa008404046058b8209c40c9818f0b421e9c27e8c4e8b831e843ce8c4f09fa065c2d045a98b7202b22d0c12f186100560178c490ade312c46a82b7056a008c00a456f805e0cfc0458015057d00be01a8031005e02b46184359920630a46128a57147239cc1ac45558e9e1c6c32986730c0619222a6c68f1bf61da43a643bf877e30f22a4c0350b6a151e1c18121022914ee4ca8a728a7317e401a80a68a6f14ac539417f90ae1f4425d817e8a5730fc41989f11472094a28dc7ab15821a0451488a50c2d012e0068c3f189209c4139822318a2275455a8de5145e28a44f2898118a630c41238033009514561c181208a23087426945019b2a163c1d9896e89ab30ac621803118a6313c68784490b5a143415b858f067202a2269cc2b1892215c3e788ab0cb6205a268c001189630ac6148612899f1a543a944cb8b5a163a264c22303ea126469c44c58efe28aa261c1f1186112f6621897f036d0ee60068c3f0f42314462481eb187a127c2f8855b0772200225bc00d187e312448488ff047d12364958c4688ef1fac61e44759862177c35b41c983f6081c0e4447193e61e22231c69f101e1e22228cc410f4607ec1038c3d18621c3c702444d893207ec27e44499856313c62488570f9e0b0c28f843d814e14ec27e441798a2312442b87cf114e105c536437791ca0ddc6264427985630b40018c23184e029c05480790116004a20bcc2b0ff21ffc2fe430f9856048c18743fb879e0f7c0f980a7032a09c21eec68f18790efe114822d18721a3c3a443b58d3e30ea1d8c68f0fce1d221d4c68f0ff21d221cfcc3918a230a461287a1156e1c2c3f8824114e6176473987cd0dc908765cf865d04390e5e61e8c4f112e0024628849913c10e5670086be871f31043d0884910a228ac2ef87751b9d0d9e0068c3f18821e846158c4913aa240c4898ab705fa08fc09187eb0bca213a1b2c7e71bf6177c429435798a231346158c49187a0bf44ec8e8086a71a940984351989a03d442b87d107760d9c62589e70a710876615821d18910c06053839f09f9045661d8c310002226461781150d550bde6288c2d0006308c613803f1d161572173c8570fa2312c4f388cd12a628aa165cc4b13ce0b0630788c8851b156c2ae8481094d09661d6812884a730fc0048c29184a30bc32987230c061e32120c7f103c904a642b87d1025108fe6148c251c5d05fe25f817f189507be4f988c883d307fc1008c310b6a185a0f2cc29184a1c2c717885483c32ab46f741d994561dd442541d5901e30ea0e6caab13ca28aa0bccc3f185a309c38f8178835b16dc437417584ea09c412381f1187630c434485b502e9067e42b87d11896279c0bfc607119105de618827104e6087c1238c3918761c240bac69f0d71059e34f86fc826b181c301894c823730b40018c23184e00c45d780b3056e0ad4045829f067e0a44009850907ea37e2089c77f1b9d040e62589e703b9019e625860700cd03be62683b3075e25b442d8c46807f00fc73f40ed92fe0e0a06dc00f123e25d205bcc4d001e368a049c11718a1013e05b804f1341019e42b87d10359012e1c182f0801b00346158c4910ae1f3c0338c4f01b605fc62087130d02012c47788d911d2238c2ff8c4b18863134453824f098a0c9c1f680ed1576276c61e81e10a06144c28f85250a4e044c1de80610706048461d84cb0b6a1ee4324884b012604d2076cc43189a0c9c625824f18821c4c615889700121f4c3e887cf18a227843d880ed0b5a147c292852702260ef41e28061071a0e0c6228c47111a21dc2e586971102024c4d1825281db310461587b1189e312c26286810a06141c0f48989186216d435b86490e86024c09a885280970034615817f18821a0438980db00ce313c62487d310ae1f443e78dc106ae076c43088ad0bb622ac55d81170bea17c40ec85ad0a26146428f85250a4e03b40778c4b0096) ((.seq (ReplayFast.packedGroup 6 0xf841ea83df03d630f425e815b186205cc0f880330146012c61c8681058a0c5e13e822318a2240c4898240858b1a04389800d187e067c6248c29184a098442a86610fb2094c45286170c8a178c2e785b70c060e0c329827991260932129c00d187e28a4517897f035f27941c18c5302420a120adc4dd189207b40f58c3d0e22260415c8a290bce259c45989c70c8e3a44628411d83d630f40068c3f033e12f46248c4d022e003c4858909120a23fc3418c51188a25b4111832301de04741b481f504f230c408081730066056c22f845d18721c340df89c712fe283412981af0bae1904303860304f6314c4a3817f135239dc142c247187509ee49489a7134a311c61d8299074e0e0a129cc3102e607ac61e81f518a2088c3418c4911fe24240068c3f1852309425b818b0ca6094c3018bdb0f19056e25e8c31006605cc0f58c3d18a212640fa800d187e067c1b48001188a0c8c1118683001e30a4612855b0ae215a42b9857d014604c42848c3902fe1c346298703125224bc13d8277188e194c61d883302b20a642e6815a84f307ac61e8c49022e314408e849903ea12f40068c3f033e0da41118c4d120a3114341890b001e26042da875d0c7e15f4452850909b228d208ec00d187e067c6268683001e25b407781eb187a312408b8c51044623fc484890b097a30b40018c23184e30a461282b9186205cc0f88033023a0a64150829f188e0484494892b1876314c3298247031609dc14385710b46028c097802b187203fc009870d07ea095c2c8855d083606fa12bcc2d000636620c5cc49120a1c4c25b869710a904760f58c49189a1a0c15c810115de2bdc5b0800d187e067c007896d01de2d0c61e811718a2088c58a8905188a2cb44858b3f16d623fc4848b4715d22c2c5a58b3d16262d5c5b88b0d166a1f4c594885716661f4459187cf1642047458f818b08be11745a88afd18721c340df89c7035e25fc2eb8b270c7e190445285f50c12181c3018b5b145e2b845728b3913d627943b687790efe2d745b78c53128e2c1c58d8af30d4e106c4d4887d16a62c0c5978ace8317047425e8c49189a1a0c15c8c31006607ac61e81f1022e314411182c518a6062c346870d187630e412380a3050e09da0c5c2c518a604740f58c3d1892313434182b9186207c40b98b61001a30fc0cf800f12da03bc08b8c51044623fc482890912162d1c25e8c29184a062c51788a513b219142ad86070c0615c43298279048e092c12b418b98a2314c3538b6f169e2c7c0f5810115de30f461881f102e62bdc5a18223162a31145968b3f16d61a0c0078ae9161612f459e8b13001a30fc624889b112e30a461288570f9e27ac4f38b5d1672062c20d89cb1392267c4bf89ff164e2d6c45485f515c20c5c3298947050a30ec4118256850b314411187d30fa211cc123846f110209dc2e7805105060a142b88641007e18246ee8662862f106c5aa8b5716e2003461f8b0d166a1f4c594885716661f4459187cf1642180c49586710cde2b9c5988c47163611cc5808c3b0dfe1bf436386d90ed61a9457c8afd160e2bc456d418b801a30fc4f389eb18a607ac61e8c3103e205cc62882230d06003c0cf84bd189230a46128315048e092c12b86530316180c2fa864484af30ec32789470b9226a412b43159d4e09da0c5cc29184a194c338818a85e7314c628889b001214d4524418b986205cc0068c3f1852309432980c70c0624ac0c542c5823a07ac61e8c49189a1a0c15c8c3103e205cc0068c3f033e003c4b680ef11fe2414484890b022e12f46148c2513ca24a44978a2f0ca622944ec8da5104a185c02c85cf0bc2056a080cc31187a225c2d88c2f02021a620adcc47186200cc0f88173188a0c8c62882230ab615c42b4857704f204c4182815b134e30ec12bc2570dfd03be62680ef1262314a15cc98108a504760f58c3d1892045c6288223189a003c341896d120a311447f89091216003461f819f097a30a46128713096e1bbc42a868b186207c401986971002194c38180c70c0624ac49289330cde314c3228641188e22942fa8a2f13d60c5c0c585b708b2311c6188033187a07c41918223058a00fc08e85a50b4e0ae208ecc4718a630c461e8c2d0006308c44c8c270b2e163c108854b0a623a2c71680c301fa03340098047023a0c14216842a858b0c8c18a82c505730c2c16c82b88317314c6188033188a30f4006818b05e50c5e20d8473139630ec36a86fe831730f461881f118a2088c61f8009185230bc2d7859b0b3a156c01f812f0262062c331811f0e461e42179cc4718a630c40f88c4506463144111800d1136308c61380090b2e163c108852d0a5e14c469b8d971b1635bc0058d931b1e361417985670ad215dc2bc803f00560c140618343008e034404b42f3988e30c401981f1188a0c8c62882231a0a33646718c2d112e000c6118c270ab612846bd8d811af235d46b58d651abe35646a98d4d1a8e34fc6988d291a4234646888d0919f633c46758ce719c233741798305062a0c5c01f82f7026200ac061869d823a3a3a179cc310b620004622832300aa011c6688cd7199e3334015829105e60b9234bc71306761f640a986ec8d1726042da851a8d13088c1df466d98821a1425b87c08ccf01dc7454647989a0e4445989d91d02314221ec527079e30ac0178c4f1892) (ReplayFast.packedGroup 6 0x30f44eb88a90bf2029c140859902720b0c2868253119e30e40d78c4b13ce233451a89251302194c61887df0e3605cc09786951d3d06be4678c39189230f44eb8c4d001e003461f8c29184a0b1c1388273045a06bc2d086951d3e1c6c329867712da03bc495892f188e314c1c184bb12fe1424505854f0b2d06be0068c3f13020d7c0d78a34858f05b40b98c3b186204841af838284a712f46248c4d120a311419188ff18523094389891717ea1a1425b82b710aa39ec4958925188e0a64625411d805630ac08d8201097a0dec6248c4d120e31444828c45121603cc017800d187e215c3e88223093204741298c4b08f6279c62988c90c1e02a414085650a1a09dc2af85830a11094e6288223097a0c8c0078c2b005e062c0b68173187630c4090898106be0b1a08ec11b1892313448388ff120a2424007802b1856226c44b8c29184a1c4c48b8685096e04745f1885518960bf44928a1b0ca6271c3ec8c0d133d046e25e8c49189a24146228323005630ac079802f001a30fc42b87cf023630f44eb88a9145228bc2fc898113ce30c462581fd02e60dac05382810586094c139827d0e261a1425b823910a9046e25e8c49189a24146228323120e3144485800f005630ac017822302360dac08e818b02da05cc61d8c31024226041af8755058f0e0c2b9875c831730ac25e836b18a2088c0f9832301e600bc62488570f9e09c414082c90ae2029c213807b07ea22a44ec8da50eba157c7278e9108b225fc61c8383056e1c34623829f1396095c19b411d805630ac25e836b1892313448388ff120a2424485802f0e26245c34284b701de215408e8c3102e630ac01784bd06d61c4c3428855023a314411181f3188a0c8c00780f31852309434b8653125624bc3378c4718a60a640c58473009a091c182831904f9062e618871310aa30ac25e836b18a2088c0f98c45064600bc0068c3f189230ec163897f17ba1d544e388010eba1b542b4818a858f30ec61880010b6230942de83830bd20b1c02185c50da6062e09886a50e0904763898c51044612f46228323001e312444d8897185230944c0835f1d3a1d5422f899f0eba1f642b986530706123208dcc49189a241c6288223005630ac0f984bd120a311419188ff1212242c079802f001a30fc44d88991852309442b87d1189611ec17389e7119a314c4c08a2f12aa24844928c3113ae311c32981730202062c1388da504fe0a1c748845d026230e43868e9b037e010c2e5841b135e36fc352882300971b14382402b897a003461f8c4903d630f40c1802b157e2aa45608991156a31346298c5103da0e4426e80f704b2088c1ef81748057060c0f58c3d001a30fc0cf84bd1892047401780f306d607cc08d81ed0722093c1e383df0af60f840158ba9175e09cc21583831872311c090870d085a217461d89cb048e0cda015c11d01e6046c6248391001a30fc0cf84bd06d607b412783c707c20f541ef81eb187a07cc017818300961a045ce8ba10706311c42e8197130230c40518c39062e1f3c08e8c49023607b40798391001a30fc0cf84bd06d6093c1e383df03d630f41f081f30306012c5d0802f173a0e0c623885d032e260461883d50b4203fc15a802b000630b46138c23056e0a840098295052604c40908c3b079a094c0ac864705c201b20cbc713001a30fc0cf84bd06d607ac61e8c49138e28a45d28646823707ac61e811d03e6003461f819f097a0dac07981831892215c3e78c4d022e003c485890518a231141118323032e2ea424c84c904e2116422a8281059214742b8811b0eba01ec50d88a8832f12f46248c4d120a3114191800d187e067c341800f12da03bc0f58c3d022e3144111890b023a07cc1b580f3005e060c61680031846309c1628c3108a609c414382c90b461684051802b01fe30e438681971d2206fc4e3897f056e0e0c13d82a1053e311c0908c53002626ac61d83f505ef091c12b8590832f060c0f58c3d18a2088c0f980f304e215c41648283050212f4191800d187e067c1b5802f189236942ad8a29145e065c4bf89e501660adc6298087053e0bda229cc3118922414622832303d630f462882230d0623fc48481f306d600bc0c1800d187e00246148c25185e2e7425b818b0ca6180c4958c4707060b1c0988b7b0f222e2439142c59892045c6288c4d0d06242c00781eb187a07cc0798183001a30fc38889810b6a3a745148a2b1d2222946d2864b16fe1dfc6f64183801a30fc0b68173187630c434f85b51bd904760f58c3d001a30fc0cf8c49023a07b41c884dd049e03dc1e383df0af60b140fa81830bb217942f38681085630e421689c7130230c408081730dc60894138442d932a0e9a215c171043e09c21d3cc51044612641a1ce910ab5060e0f58c3d058a07d408e80f718920e4426e81ed001a30fc0cf824f078e0f9c1ea852707be12f41a18c3102e600cc051812f026230e438683a718a227544818913132a09041388273044a06440c18a730a1214ac0bf8c52874f05cc61e81f501ee30fc0048c29185e088c24c8e5304e21424130885517a213643ec878f17b61c8a1a1c4dd03d630f40068c3f033e12f462488970b621c444c085b51b6636ac31f8609114a28d44f5877f0a12074c3618755188e1a1c628885d15790b1608e80f718920e4426e81ed001a30fc0cf824f078e))))))))))) ((.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x9c4389809f0a35062607680f718920e4426e81ed001a30fc0cf824f078e15ec0f58c3d0056260c0078905120e2afc6228c510eaa088c3ae40ed83d630f40c1800d187e067c0158983097a312461680031846309c6148c25189a045c007890b1212241447f8abf0d063144622896d0eaa088c077875d0ae2159c2b585af01da03cc0f982710e2612dc744885517521bb45d387d9058a28ac0e68653186227ac62980c7086610e42cb8e8b00ee00fa076cc4d0d062afc0158983097a003461f8c4901da10ec61885b511e637cc31f877f114a28d2076cc49189a2414622802b130607ac61e8abf022e31443aa800f1216088c3ae85af001a30fc0cf868312da03bc47f8a2b145207344f589e7114a314c30b86450bc2180c4e48947083626a4252402b897a003461f8c4910ae1f443e7802b18821c4c3368c4d03da0e440d78c2b005e03d41b98351079e03b462589e71192183c05480af00fe01ec61a8c3c81db003461f8c4900563104389866d189a07b41c881af18560d441f08527079e16ac2bd836718a212f41b980f5005e2b0442b87cf01da062461e89d7115217e4053820709ea30c44c08a3513ca09e418cc89110ba0f0a13ccc5318a23104389800d187e27244e3841b1d2236542ad88150fda21420c4cc2b005e31045608713097a312442b87d10f9e07ec24c80a9014e142403d88f1067e22a442582b71436177c2f3886e81db00ac62087130cda3134127800d187e31240f68391035e30ac1a883e107aa0f3c2d5857b097a0dcc07a802f06ce2b0442b87cf01da314c0c48c3d13ae39044548a2913d619742fc80ab12fe021c04582b7056a0e0c14f8c470242217461d816306321fb44288849047e174413c41638b26058c2cb431998a2313461680031846309c17b855b082a095c18bce8b07ea00de6f8803700250bde2968419094e12c412b4189985600bc0768c5318a231045608713001a30fc624889b113206240fb8c31023a26043aa838f0466156c748863d138e222420d89ae8313314c6288c2b005e2b04389800d187e312442b87cf0152029c2138087012201ec03b80cd115227640c48a2b13d60ae4165c5630b2e0b1e20d863c8573308c61385330a62030a0c4cc4913ae003461f8009185230bc4bf898113fe0e0c6188121187604540b587890f16168440381890e4503b66208ac1001a30fc4f2863901da28aa0d7cc4900563104389866d189a0e440f68ac1097a003461f8c2d0006308c6138c29184a07ac0cf84e30d0238fc26e8c3d049e06c462988491c7a203c40a88110af616ac1f086611876194c480890311263114628849f020636542c8858f13d613345178a2b114a27644bf855b08b206bc12b802f07ea0adc15a82a10522004a0d7c00d187e067c25e8c49057230c401986170706178c2e7824c82071f4c3e8841b08e611f2015c4bd001a30fc62488570f9e00ac615802f01e6040c55f8c4d03da0e441b98351079e06bc50b820111390b062fc80a6835f003461f802b1856040c55f8c49189a0e440f68351079e12f41b9899101e600bc42b87d1035e312c4f38a2d1192275c3078c3d03e602a20d7c00d187e00ac6158103157e3124626839103da0d441f083cf0af60f7c25e8373156a31445548c5313222b04079802f0fa6215c3e887cf049e046c61e89d7115228b432e85f913d6029c0fe8c310e22047461d816d048e09d46cd8229083611cc61c8623188e24644498484823b30c40068c3f02421a7c1c185b91bd9046e6288c2b01e600bc6248c23184e215c3e781f30446109c05480a704ee0334043807b00ee08f445480c313b214c42af4103805630ac079802f097a003461f8c4910ae1f443e7811b03da0e441b981af0402040c1a8857b079e149c1f080a9014e01ec45489d7116627645018c3d06ae314428482230abe111c243811d03170b04625411d985602a46168003084e130419f83f507e6105415f41039856080425e800d187e255c60a8103189224146228c2b005e03cc25e8373023a241c007839103da0e1c1ef83cf07c202a405382b5058e022c03d801b031609c4129c0d5010106be25e802b1856046c1b98c49072207b4079802f001a30fc0d782cb06a20f7c2bd83cf07ca0f841298c3d05fa07cc21588b313b2191c05480a71872314403c80770e1a088c13882770abe05b40b980df1d5a30ec6188c53134a260431e42cb8236003461f8957020631244828c45120e003c0d784bd005630ac08d8373072207b4079802f070e0f3c1f08253058e062c61e41af897a00ac615811b06e631241c881ed01e600bc0068c3f10ae1f4408e8351079e094c61e81f3035e0b2616580a884a730ac079802f1892215c3e789d7115228a42fc8981014e07f461841af801a30fc0158c2b1892046c0f68391005e03cc25e8373023a0d441f083e5079e15ec38988570f9e07cc05480a7010e024403d807900ee22a445989d90c8e3144111855f1d5a314c4f2881314561e244bf89810a8d047662481ed097a003461f8957020631244838c51120a31145f98957185a000c6118c270fa61f4412783870b560f8415b82b507060a8414f828f0522311c09081d70026121461d8c5307ea300c17b411b805630ac079802f097a003461f8c491852309442b87d10f9e3134484890511fe241c6228c510646046c1bd8201023a) (ReplayFast.packedGroup 6 0x227c45088eb11da239c46b8c4b115e31340f68c2b01ea093c1c88c4303620f7c2d583cf07aa0f8404f89830c16314c51889eb07ce15ec01781f3084e02a405383f5019a0cc4043809100ee065c4818913047a048461d805f02da091c10f822304e630e44ca839e847b314c6258c43185a000c6118c2705320aec1a6841103be164c2cb823d083e119c061832907e5077e0018c2710ae12241c2832a832f30ac01781f3015202440068c3f0c16314c51889eb18a2088c0c4805f0aba165c34682c6813f30ac0178c43001a30fc15b82b507060a84623812110ba30ec04f819703fa30c438889811462182c4e489eb18a6106c2494197985600bc05480a70122006c129805e813f30ec0b68c2b005e07cc05480a70122017c111821f031e314461c85a1132a1c344c089c680bf30ec0b6800d187e09c413e8261048e314c4f2860b0f12260408a402b801a30fc62484bd0056260c02f8c410e262b043368c4d03da0e4404f8c2b06ce00bc07a835106e615ec2d583cf03be312c0cb89e709f228aa0efcc51097a30ac1b980f5005e310456087131306312442b87cf049e077c27984ed09f210ec21a842f014e01ec45489d7187a109c1fa82c918a6095c08d42c9986231045608713001a30fc44b85b103c2204c2ef85e710a21adc4e386db0d0d077e6288c2b005e310456087131306003461f8c49145628a44f589e513ae27646298c3d023606240fb8c31071e08cc2ad8e91138e179c2f181d91be5062661580a9014e109c0438077019a0ae208dcc530596314204fcc4900be3104389866d189a0e440f68ac10056260c25e800d187e30a4612819f09c61a0471f824f0362314c4248e3d101e205440885ab0cc230ec3298893020636542c789eb1455017e01584bd001a30fc62488570f9e027c615802f01e6017c0f6839106e6046c27c8197049e0f1c1e780a700f622a44eb8a17031230f20cbcc2b10ae1f4462589e7119a2324550860f1c71062625e802b023610ec6188711085e10d427c84f3013e30ac02f837318920e440f680f3005e260c616800310ae1f3c12783c70af60f3c1ed80a7084e01ec1fa88a913ae22cc559835718a20e9c11189c70abe178c22386b707e6041424581a4823712f42d8809f1856017c1b98c49072207b4079802f15d600ac4c18b3d001a30fc61680031846309c42b87cf03122afc5548ac1156a0eec5b78c53163e31441ef857b0b560f3c1e4811b187a275c4548a2d0bf202ac4f589e7014e2d7459c8c4b03fa093c043808b012230c45a18ae70e220b146cd85930836107c0cb822b04520ae47458c39019a104c20886230026311401d801e832f31442968c310e222b845ad8c3d16121a9c1dd857b16d62d245b08b3f162a065c0d789cd03be0d0a162cc31187e092c1238c3b0d3e0e520efc40f094d06be61680031846309c25584a9006f00dc15c419798621c4457a8b4d16262d5c5b8800d187e2c3459a87d31652215c59987d116461f3c59085e31122223442e89bb138237cc35b8b27165a2cc45aa8b511bc61a7c3ba876b0d1e1a4c5788b0316362c1c57f818b95da2b3a08dcc2b01e600bc0068c3f10ae1f440f9811b0591062625e809f1856017c1b98c49072207b4079802f0056260c0068c3f1846309c5158a2913ca279c4eb88b313b2314c6258c3d18a2093c0f98223078e15ec1e7855f0152029c21385330a62021c03b80cd0185017e04f8c2b01e600bc0158983097a003461f8c491136225c42b87cf189a003c4858909120a241c55f8c5100be13b427c843b09ee10d42178c310e2236c474e8e91133e062461e89d71d421a3c4548a350d3e1dac2fc8c3b1d3e029c0b6822d0fce014a0c4cc51189a2afc2d88c2b01e600bc0068c3f1892215c3e887cf074e15942d780a9014e01ec03c8077115233346768a03199e062c68288971af604ac44c8d831b1236046bc8d731ada359c6b08d5b1aaa353c6a48d411a6a34b46928d1d1a2a3434626800f19b2338c61680030002308c61380870116334466b8cdd19c2339c6758cf51a0633dc33b896d01de24bc629841b01db3a2c2cb405f897a31246268905188a0c8c4838c51157e242c007809f185603cc017802b1306003461f8c23184e0b9c5158a29039a0dac4f589d713b2314c61e81f304461d742b885650aea16bc05480a7084e021c03b80cd057203b4138827700be01c40b6823d138e30ec0618e9103be0482076cc53189a1c4c48b8e890d0a03bc20d8596813f00ac4c184bd001a30fc62481eb033e060c61e80ed03da0e4407b84dd049e0f1c1ef815b013e07cc0c48ba9087609c461882230b6a31440bb89d518a6279451a418983d630f404f81f30056260c07680f718920e4426e81ed001a30fc0cf824f078e0f7c0ad818907ce15ec0c184bd145628a44f589e513ce22cc45289d90c8e314c628840d0446157c138852f0a5a14c434081970c6e178c304864a813f00ac4c180ed01ee31241c884dd03da003461f819f049e0f1c1ef815b07ce15ec0f58c3d097a225c2d8809f09da10ec61887110b6a1adc343842d138e179c42e8db31b56311c30481d282b707ac61e8183001a30fc5548ac1156a314c0ba822318a1027e0c480ed01ee31241c884dd03da003461f819f049e0f1c1ef81eb187a060c015898302b628a461888b30c8e07c46288e910446))) ((.seq (ReplayFast.packedGroup 6 0x30b40018c23184e02a40438091032e30f40d78a27141e099c27984ed087610d42178c31047a0ec4629811b051a30e474582350ab5099e0d7802b1892227c4578c4d03da0e444758c2b01ea235c625824f11ce310c0d8857b0b560f3c1f0805f18822b0404f8197005e23b4054808b010e029c62883e30a4e0adc1c1829f067e048431c85091876314c248849705d6058a0d7c02b1892227c4578c4d03da0e444758c2b01ea235c625824f11ce310c0d8857b0b560f3c1f0805f18822b0404f8197187a00bc47680a90116021c0538c510e260f9c1f188a1001a30fc0d789831462182c4f58c53051a099c173c7ed10a20b263b3874e851b314c6208713189a003461f8e910c7a271c20d85e71b362054425426798a2312c2ad855d081e120414682eb095e108c0ef834c835f31446218c2d0006308c61382b7056a0e0c14f833f0036048431c8081002630ec62980d507ea058c17b8257082a156a0cbcc4911ae312c4758c2b005e23b4054809118a23104560871311ce310c0cb8983035e13cc276843b141e08f46298189023508f66188c4115821c4c0068c3f03c20b2440985df10a21e3439586b6835f260c615802f014e01dc054808718a2003461f8a310c1627ac62981890b2e046c20d841f032618f43314197985600bc0548c43056e0e0c19f81210c7230ec629818902c5027e6208713001a30fc6248903122608fc187405f989200ac4578c4d03da0e444738c4311ae312c0d883e707c20f5c1ea83cd07ca0f3c2d5857b07be093c4758c2b01ea00bc47688a1113e003461f87d30f9e027c50f8a2315522b0455a8a0518a6314402f81fd03e630c461e8711077e030461d811d0d3e1afc6f9868f0bc6173c2eb8c3905ce05c4622827510ea092c4da86fc818305b4123827480bf3144615802f1896310c05480a701160244060810b00be08ac1df80811862006c00c8173057604cc036827305320564178405f801a30fc02f827104ee20b40b987890d3e30c2060cc4b185600bc0548091010e029c6288c53084e01dc0c4822307ea033419884450abe017c13884a1024205cc1c1823d0842110a04fcc49005622bc62681ed0722239c62188d7189606c41f083e3079e0f7c4758c2b01ea00bc47688a1113e003461f809f144e080405480a70116030461e810b032e13cc21d8c310e2206844818913121a0ea41658c45187205c413882270102006c15d82e50532265c6e88c46834330c43888c4d188606c42bd824f18a20efc2ad8e910c7a0a144e389a51346223461d8c47188a05b414c804d05b5065e62182b50706006c62381210102217461d80d502da09c413e8713048e0cdc4e440c1800216c462488d7189623ac615802f115e31340f6839111ce310c0d883cf11da03d410080a90116334404380a7144e0f9c1f085270af6093c0958d0519b2338c44b8899084e01e403b8331199a333c66b8cdd19c2339c675819709e613b421d8435085e30c46bd8d830e2236246c08d791ae635b46b38d611ab635546a78d491a8234d46968d251a3a345468681a11206244c6768cf519fe340c6858cf71a26193c68d8d231a5634cc69e8d431a8e34dc6a680c11aa635bc6ac8d751abe35ac6b241a1989631441d382230abe271c0ef885d03420d320cbc001011633440438c43112e226415b829f067e360c28480bf893a10946bd409f989200ac4578c4d03da0e444738c4311ae312c0d883e107ae0f541e683e5079e16ac1ef824f11d630ac07a802f11da228444f800d187e027c4c18a310c1627ac6298197187a02fc0fe8c310e2206bc4818913121a0ea46228c3902e2370c02882cb05ce099c3fe8d9b0e9e106c3b589c90bc637ca173cc39008205c461887111886003461f82750496091c61d81210d3e0a6437e86bf0576106c4d4869306160b640a342cb987a30a461287eb047e1d3c42a871b1ce506be0fe8c3118a6313462581b107ce15ec12780f518a20efc142855b0aba103c240852f0a620a3431b809d010e022c0d7428598621c44629800d187e226c44c8e910c7a271c20d85e310ba373c34f89ae817f003461f8c490056227c45088eb11da239c46b8c4b115e31340f68c2b01ea093c1c88c4303620f7c2d583cf07aa0f8404f89830c16314c05f80710e261a341428272817f3124015889f114223b447388d7115e31340f6839111d630ac01780f51896093c62181b107be15ec2d583e307c20f9c1e783d5013e065c05380a9010e022c04882cb121a31144898903021630f40068c3f1306182c5188c29184a02fc06a87fd01021d3c00d87670e360b94329899705ce271a05fcc490056227c45088ed11ce235c4578c4d03da0e444758c2b005e03d4625824f188606c41ef857b0b560f8c1f083e7079e0f5404f8197014e02a4043808b01220b2c0068c3f1306182c6298a3113d630b40018c23184e215c02f812105320aec1a684110036020400980bf0662111419581df07de164c2cb84430496106c5058173139e179c1388a6710a90b9e2f385d510ba253c33c42cb8216003461f89830c16314c51889eb188630b40018c23184e314416580d504520efc0408c391862006c21984391d16165c386841b03790b2e6288c4b188630b40018c23184e215c02f812105320aec1a6801b0102004c05f83310656077c241855e832f003461f8c490056) ((.seq (ReplayFast.packedGroup 6 0x312402f87d10f9e06ac62681b107be149c1ea83e109fa13fc40e83ed0be618d41978c3d067e0adc4488b9d10de07dc0cb85a1032209c20d5c1db0056313c03f820101e60db40178c4900be003461f8c2d0006308c613800f1212241447f89070d063114628814309fa14742be85ad0a3e149c727835b187225b438680ef035608f413389c713921d74748822b0ac606b41c182b5056e09ec6238121051e0a7c62989ab18763a2c25d82450b1d06b63e887cf0359099e6248c3d0be6313c0a184fd0a3e144c28e800d187e30a461280e7032e192c1388603045a194c38d87530d2a1a3c2d0423d98a20804079836d005e0e9c11189c7032e09c20d5c683185230945ce81e507061f640d58c4680ff00ac6278c4900be003461f8c2b03b60da403f8c4109c61c4c3408c530cda21244258259189a19844078815047e16ac0c3cc3b026b3654449810280ff00ac6278c2b03b60da4624805f001a30fc42b87cf00fe31340d880f7049e0f7c29383e7030e30f42f988a9103a22cc62881af03fe07a461885d10bbe179c6ed86430c1207dc11884eb03a609340e88893026908c633d8c51189a312402f81db03620f9c1f085270af6093c0158c4f06d230b40018c23184e215c3e785570a0e314c25a81d105320d2c67e82bd070600b40098331052a077c19585630196105448c82e3052507de3e887cf130a21ba0e8c5e70ba21f4c3e88c47134622020d7cc2b189217cc40e81db189e13f421d898918621c442da86b71b5e1a3c34081a9919e30e20c3c07f189a312402f8c2b03b606c41ed85270af60f7c07b802b189e0da400681f5035e13f427f8557035220741f6814318a600d403185f30cba17d46288903030d06be0158c4f03ea30ac0ed8c4900be003461f88970b6230a461288570f9e10ec4c48c310e2216d46f986b70d3e30ec0b681af1166240c48988a90be617d43438127085a10ac13889c7044608942f385dd0dca19043018e1a835f003461f8c2b03b600ac627843b186216d46f9869f187605b438889890d6e04140fa8c4900be31441d381430446271c13885e71bc218fc2fa819c835300ac62781f500fe3134624805f1856076c0d883e1079a149c2bd83df01ee0da427e84ff0aae20740a18c530be619742fa8c51120606a40d7842b187210b43868615138e268c44883c280e301c40b682550c2906be38981270bc6013a0d4cc4918a2240c0158c4f07da07d4615805f001a039c0cb8187824e10ac1388273187208940c3842d0a6d049e0068c3f0e26049a0cbc16d02e630ec6188121130a0e0a093cc2b0b621a0411f88550bd6180c044407f8056313c61581db06d2312402f800d187e226c44b8c29184a003c484890511fe241c3418c4518a2050c03f8b9f03d2185c32280350bc216d40738603138e30c43298e9102e610ec38d899f09fa1f7c2be8513074e133c2d0407f98a200ac62783691856312402f800d187e30b400185b1185230942f985f5187a07d4111807f09fa15f428c85250abe1d742ad81a3088e039c22c848b042617ac30486070c06194c0bc8401066a0fcc0ef84c1053e0d1a03fcc51187a088c62781f508762624618875d0e2216d42b686b7020a067201bcc4718a2088c62781f509fa15f428f85231c9e0e9c2ad82bf18720b64386830b134e272a015cc4900be00ac093814d00fe00dc46b8c4a829b003461f87ab18561e6c50a8a2105f9049e62481ed189a22bc48284bd0646311202fc90b0722313201bc00d187e00ac3d58c2b006e1e8462087a7186205cc079802f0f3630f43d68c49185a01fc45788e700be31341dd8c4318a60f7c1e7852707aa09c413980a9014e109c0c78247011618140938133187610cc74a407f801a30fc01587a118821e9c61881730f5630ac079879b187a1eb462482fd1166276450c8c51044609c41ef857106a2003c482875d1889017e0068c3f00561e8462087a7186205cc3d58c2b01e600bc3cd8c3d02021eb462488af144a31341dd83df079a10ac1388c39044608943868c51009e265417d4037989223b41b584bc8057312401588af11d623b447388d7189a30ac6218c4b03da0e4401780f503620f341f0805f18822b040cb807f187a00dc27c83830c72053201bc07f187a065c624802b113e23ac02f8c411582027c6288713115e31340f6839111ce310c46b8c4b03620f9c1f083cd0af6093c61580f5005e23b4450800d187e046c629814d07060a644c18a3113d6074c146834d013a021c04582e7006d05366208713189a312c1278c4907221f4c3e88c470242217461d817b109219843f381d1187224044498c45110601440a6417b988e1f4c3e8817a8237003461f86390c16260c1c1407f832e3124015889f11d6017c6208ac1013e314438988af189a07b41c888e71886235c62581b107ce0f3c2d5857b049e30ac07a802f11da003461f81f700fe07ec61880af1302021c0458a310c1627ac629828d035e0a641a68037035208c408d82b90666077a01bcc51189a30b40018c23184e15740ef8333066200da0d7cc5318821c4c6268c4b049e31241c8800d187e1f4c3e88c4710ba272420d8d9b102a212c0bdc5d102f6224c4414197989200ac44f88eb00be3104560809f18a21c4c4578c4d03da0e444738c4311ae312c0d883e1079e16ac2bd824f185603d401788ed1142) (ReplayFast.packedGroup 6 0xac627837700be313412783c107c2149c450800d187e13fc0ea84c711e2180c1a940bd8d021c4c03f8c4911d222bc0158c4f06ee017c626824f07820f8429388a1001a30fc0fa80bd09fe180c40884c706a719242a4878886a31a04389807f189223a462188d9115e00ac627837700be313412783c107ce0f5c293857b1142227c0068c3f112e22646148c2501ce263c32486090c0602f461e83b1187205c40ea826d068e1fac73d8c51019624046228e4f08ba01042748491092e15740a5844f0c6d0d1e42a87650e9d07563408713189201fc457802b189e0ddc02f8c4d049e0f042938c29184a0e8427f8c53098e23c442a858b1cf502f662781f509fa13fc24c88f118a20d7442a407f8056313c624805f001a30fc03f802f06da02f462087130cda313407a83bb0b560f341ec8187043a0bd419b8989036e10ec61881350bbe179c6f986b713921a8c34f868f187630e4026847902d23a140af8c45102a2404091413598821c4c0068c3f109604d40ea433787c2313c1b6802f05f6081c618838311220cd62dc81f685eb3104389800d187e311c090885d187604d42e8867d049a224c0d5c23f024504d662087130cda31340158c4f001a30fc424884b0cc2204c40a823f026a314a0c3cc410e2619b4626802b189e003461f84e30d02314c424884b0cc2203c40a8187047d02f60158c4f00fe0db40178c4900be003461f87d310ae1f3c07982010356087405e8989036e10ec2178c310e220bd4626824f07760f7c2bd83cf0a4e0f8c1f080a9014e022c048807b11522074459850318a2131c25d84b518a6086c61c88cf0452393c19a855b188a17642f38e9110e9086e6268c310e221a3c35b85e30b72271c4e489991346086c623433590262154194c72f0f190bd605e802b189e26240db843b18621c440d5821d00fe0804079836d1892017c0068c3f1136225c0078909120a23fc48383291d42271c4e48c510d3e3a4461d899f02da1a3c26486b70bbe173c17a8273047a091c4b6824d18a6093c21f8299009a11e44d18dfe85eb3144622802b189e0804079836d005e312402f828105ea15c405480a7011601ec40e810b066e156a11ec16d001a30fc6248c29184a09c4139822d048e3a7c629871b088102f60d5802b189e01fc10080f306da312402f82fb017a07961dd8c4c817b00ac627807f06da03cc10081ab05fa00bc3e887cf001e079405e85d10bbe2554126886f070502f601581ab043a07941948c4900fe03cc627836d04020bec21f80bd120e314447f890905fa00bc19a823d02da05cc61d8c31024216e41c1423d9892241c628800f03ca00ac03f81ab043a242447f80bd01e6313c1b6820105f610fc19483350bc2271c74881b7120a3114017805f047a0c0405480a70a3a1484045807b04e2042c19bc22b05ca0a440404335836e003c627836d01e6080417e802f0fa21f3c4378383024230ec0b6823d05ed0ca6624890718a22414007889b112e1c4c25b8685138e215474887e7133d0796624807f01e600ac627836d040206ac17d843f017a241c62888ff1212003c17e821d005e1f443e7819703ca310c62b886b0b72177c4b6830f06520cce28e850d0a2609c405480a70b4208ac045807b065f00640404329989e003461f8c491852309427e84ff06020fb425d82810272314c46782710b4224bc61c822d0d2a194c38d8750861f30c4624890718a2241462288ff001e313c1b6802f001a30fc44d8897113200246148c25096e21543f38e7b187219ac492892f12561174629899f0976272c27f89fb0836144c3c48353135d0bee1e78527060107960158c4f00fe0db4079820103560bf40178197189223fc484800f043a079417d85df10ca25b411e83830602311c090851d125230ec139824718a50bee0f2802b189e01fc1b680f3040206ac17e802f032e02f4624890718a223fc484800f043a0bec17b85e504790bf6161851f06010bee0f280bd1892241c62888ff1212003c01581ab043a313c03f820101e60db4017800d187e30a4612819705ee0a0428688cf04e209cc27f8d0f187208b42638c53106608f42ec89550cee2a7454c86530f9a26cc372423d801e08f44b642f7989e0804079836d005e312418080a9014e1474289808b00f609c411580810036006415a81f70b4108f6627800d187e30a461282810a1a09cc27f8d0f098e314c6dc892f10661344329871b0f1907962d88c49120a311447f8909001e00ac0d5821d189e01fc100836d005e30a46128713096e1a1448b88550fce39ec61c892f125619bc0208c53188e171468782990bd2147c43282b6817b31244838c51120a311447f8909001e06ac0158c4f00fe0804079836d005e017c0068c3f0932088c27e851d0afa143428f8e4f0eba029c61c819700f609c405e868503c906ae03f80f30056313c1b6802f1892017c0068c3f10ae1f3c0ed81ab0876262461887110b6a37cc35b869f187605b411e8c4d036215ec1eb827b138e0b9c61e85f30d1e22a440e8c39116631447488e4c85cf00ac6278c4900be04141d3842d121a265c61c8c45043e071213dcc4d1122223442e8c45188e013471d423d8e2200ac6278c4900be003461f889b112e003c484890511fe241c34189c718a23a444cf868f0db630f40f284c88357076c0158c4f00fe0804079836d005e))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x22bc62680f700be093c1e083cf040202a40458cd10122021c05383e107aa0f3429383df1142003461f88991852309427e84ff098e12ec260834118a6360c47a80bf187a0b9c47880bd0f1a1c6c31842e7811600bc1738c3102e604bc13883598032094a173c8910e2216e44c280ad139215bc4d280d5187605b413840bf912e02fa05ec8910976314c263800d187e1c4c47888550f1a1e2438b80bd187a042c3f38c3902e201b41378c3b022a01344c2808c84df1a7c3528131186102f60048c29185e066c0c6872280ab312403f88af189a03dc0158c4f06ee017c12783c107ae0f342bd83df1142227c0068c3f185230944748c43017a09bc4c4843b18621c442da86b90d6e1a7c61d82e7187a1a3c61c8357068e01542f3867b0ce6271c329871b0e9e06a43f087e309e20d0c628434782da313407b802f040209ec467827318a2091c0278c5280ab312403f889f114222bc0158c4f06ee017c626824f07820f5c05e88e9188609bc21d8c3105ce1c444c485b50d6e30f4347835715ea2d340068c3f15d21924304860300a90b9e0068c3f00fe31244748c430056313c137843b18621c444c485b50d721a7c61d816d0d6e02f44578c4d01ee0ddc02f824f07820f5c1f2857b07be07d41738177138e273c62982ad90ba09ec4d38c4700ae0ab4182426f817a01fc62488e9188622bc62680f70056313c1bb805f049e0f041f083d707be228444f800d187e0d1c13785d10bbe179c1ac88951206224c628824d0706018c0198c310d1209c40fa8c3d06ae37ec347869f0e9a30ec3b1876b018207521accc4900fe22bc44f88a10056313c1bb88e9017a0d1c13786730cf618842f28c4311b2313407b805f049e0f041ea83e50a4e15ec1ef800d187e22640048c29184a194c1ac8c3d06a21c6c0ff874d0e9e30c43f087df0e2a1e343c884c713f61a7c35881d118761dc414c8479009a268c1824359989a03dc0158c4f1892017c0fa842b074213f461c8c53093210b40d08c50868f310c62680f71892017c12783c107c20f5429383cf07be00ac62787d30fa200bc1008383056e0e8427e84ff188e048419f8c5310ba30ec05989a302da220424282710b8e224c0c9835084df2d2c05e8c4900fe22bc0158c4f06ee017c626824f07820f5c450889f001a30fc5748347187a09bc0ff8af5186216d432486090c0615341ab871100a90d5e61c8171187a001432689011206311462886891006117402087490d26051a02acc3d189201fc450889f001a30fc6148c2500aa314448986530fc20d4e38d874e80ab312403f88af0056313c1bb805f189a093c1e083d71142227c6148c25038a1984329871514d601520e2c689187a003461f8c49185230943a787490e361a3c34986531872243c0b881c480ab2dac624807f1142227c3448b150b6a30f458480bd163e23a46218b2711b222bc62680f70056313c1bb805f049e0f041eb83df001a30fc0008c29184a198432989190e361f7c3e18719111a1d3457f8c3916ce2bec349817115da0d4c34f86b11876271c3b880c11d2221c462981470bd2268c02a85cc86a72c1c58d8ae51672312403f88af0056313c1bb805f189a093c1e083e716862cec4508ae3113e2d6c5a48b1316c62cfc5ab8b71001a30fc5868b350fa62ca442b8b330fa22c8c3e78b2111320024579878f098e27ec5ae81d3165e311c09081d713462c0c5478b5513962db47488b4f15ad09be1a380bd00fe31244748c43115e313407b802b189e0ddc02f824f07820f841ea852707be228444f800d187e0e8427f8c53098e09bc1a8889511262a740eb88330706018c139426f801a09bc61f4351987a003461f8c49185230940d4874f0e921c6c329891318a2233c61c868f0d2a30c40b98033025d06a66148c250cc2194c3f087df035231421a3c0bd00fe312447488af189a03dc0158c4f06ee017c12783c107c2149c2bd83df1142227c0068c3f185230940fa842b074213f427f8c3918a61264263842d18a2240c48981a10ca609be301882f06a5068651c87e514e502f603f8c4911d2310c4578c4d01ee00ac627837700be093c1e083d70af60f7c450889f001a30fc3898681017a262421d8c310b6a37cc35b869f187605b41378649005e09ec4e382e7187a068441f87630e9d0686624807f1142227c4748c430056313c05e843b18621c4c4c485b50d6e003461f8df30d3e30ec0b688af06ee017c626824f078215ec1eb80f70d020f7c1378649005e09ec4e382e7187a0ec461c89c9174e2e945bb88d907ca226400488550472299c395814703421e3402a84e513f62a244d18e7103ad09be0068c3f0d3e30ec0b686810e2600ac6278c4918523094301877f0ee6215411c826f0fce1fac3498e7b06ae30e2137c2390cc205b444b85b11852309461e868703ea1f6413e8653048e225444981d5953a314a05ec6810e2601fc62488e9115e00ac627837700be313412783c107c2149c0068c3f1136002405e802f040218b41c183a109fe311c62984c711e2268c42a878d153e1c5c44a8bab06b2291205ec6810e26312403f88af0056313c1bb805f189a093c1e083d71142227c0068c3f185230941a880bd187a07540ff826d04de30c42da83b10c921adc61c8603068e1a4c3f58e7b06af314448081c5988a11740e241d58d0201fc62488e9115e) ((.seq (ReplayFast.packedGroup 6 0xac627820501f6312402f8c29184a1f443e782fb05fa0794007890911fe241c07f8c510ba217642ef89550cee0934329838310de21ac17b82810272143413988cf0352168427f8d0f104e30e434a84c718a62a644d985e50dc503fe0158c4f00aa081407d800d187e00dc61e8799185603cc17d8797186205cc01787270f2a31240078907087e31444b68333186205cc61580f3005e313c07d800d187e13fc18084c709760a0409c8c5304e636e4419892f09a21e1c1378114806f00ac6278055040a03ec624805f112e000444c8037131201fc6158093005e03cc4578c4d07760f7c1e785270152029c043808b19a203fc2158c390e1a06f44488c4311ea10d421783411af6360c212850281ff00ac627898900fe30ac0178093040a003461f87130f3a06f461888910876310a03fc00d187e31243d28c310876310c47481b6806f00ac6278055040a03ec624805f00fe00dc615802f01e6024c4578c4d07760f7c29383e10856113427f80d91872314425d819700e2314a049cc4910ae1f3c10e873d0e7e22a201bc05500fe00ac627820501f6003461f8c490f4a1e640748b9f012618bc61c870d006d024e61881db006605cc6278c490146087c143851304e225f407b809281d330c40b98c4f00be22bc4748c4d188603dc1dd803301d100de0068c3f00aa1e94618817300fe00ac627820501f6312402f81db006600dc62680f7077603a61ef852707aa09c427e81910b4100de624800d187e01543cc802b173e17d43d28c3103b600cc0b9807f189e081407d805f185a000c6118c27001e24144838c4518a2050c111897d1cc638b428e857d0a1e03fc07e8271074e157c01f80e901ee272c4b680ef006e314c15c869d1d1500de62780fb1346311c14c803681f70da41b6836f03b630aa03fc02b189e0814624805f001a30fc3cf87950f3a30ac10e8c31005e0db407988af02e631341dd83cf0a4e0f542e080a680ab00ac6278c4900be003461f889b112e01fc457889f11420ddc626824f078215ec2d5852700aa31040c381350e2619f4615809f0bbe179c62880fb1312271c1298e91087630c40bd8c3d017a0ec4480899e82f731446208c4f03f61264281855b11e208cc42840fb989201fc44f8055115e00ac627837700be313412783c10b56061c04f8c51185600bc09a85e7188219f438983e10a4e22840068c3f089a30f417a8383017a2254480889301f630c410384ff098e12ec47881d481f730f462887131136225c4c283b1138e3a444cf40bd8356310202acc4900fe22bc0158c4f06ee017c626824f07820f341e783df1142003461f80f700aa30ac01782010152029c04580bd131203ec2e885df0bca179c0de8c3d0216094c21d8c310d6e373c347869f187230ec0b8834700da01340e8817b11720932129c7d10f9e21a462141bd938e31244578c4d01ee00ac627837700be093c1e083d7079a149c2bd83a7085a24340278997187231146298171008212ec721850281f700ac05e898900aa30ac0178c49189e01fc1bb88af189a03dc02f824f07820f3c10080a90122022c05383d5079a0f7c450800d187e226400480fb04a6042c0de8c3102e610ec139827100da310c34880d511aa224404089c9003204cc0ac8c3b0d4a20b44d28e4b0f1106f602a8c2b005e31240158c4f00fe0ddc4578c4d01ee017c12783c1079e0804054808b014e228407d8253021630f405e89890122021c1eb83cd07c60f7c44f800d187e30a4612871105ce30e41ab8171119e09cc138806d18a203543fe805112262434040874f188a006c38d81bd05ca194c4cb8831138e29cc33c885d150a22e44a742e7987a0ea43478c510d1209c40b6817304c7072c61d4253805602f44c48c4f00aa30ac1008c4900fe22bc62680f706ee017c12783c10af60f7c2158c390e1a10b44e385e31122310c21d8c310d6e1a3c17340fb805602f44c485b100aa30ac0178c49189e01fc1bb88af189a03dc02f824f07820f3c10080a90116021c05383d7079a0f8c2bd83df1142227c44b8c2f0e260d7461e810b06be30c40b9843b086210dc0368c431122271c1298c3904c620fc3a480fb0d35098e61c8c3d0e2600ac62782011892017c0068c2d0006308c613885504721fac13e8c511d22156c2ae81470296124410882eb0032055c12e82630025094e0858c3d0e261f9c4cc899d10aa311417282610036094c729435f80aa30ac0178c490056313c03f8377115e313407b805f049e0f041e782010152022c05388a106ba042c61e8091079a227c0068c3f076230e40b8806d00a20d7c2f185b911ea22f445c824d009a118c61d43678d3e1e221afcc4900fe22bc62680f70b620154615802f0056313c1bb805f049e0f041e782010152022c05388a106ba042c1e6889f187a0ec461c817100da014438980bd1312003461f8c25015a10ec6e7869f187609ec4e385e90cbe21c42e2435d8e2600ac05e898900aa312403f88af189e0ddc02f8c4d049e0f042bd835b138e178c44888f517be310c1738bf086b71c4c0158c4f1892017c0068c3f074e244c5338855120608fa173c02b017a26242d88055185600bc624807f115e313407b8c4f06ee017c12783c10af6003461f8897015a10ec35b8dcf0d0e1a7c2168c3b138e05b413d40bd80020154615802f189200ac627807f06ee) (ReplayFast.packedGroup 6 0x93461d804d02da01b2077cc31187e1e5c1408165119e30e434786b70d7e173c34f86a3049a30ec026847302da091c0af40a580ca00ac6278989036e10ec6188711085e10d401b80fb1892017c0068c3f00fe16d435c86b70d3e30ec0778c4d0356093c1ef85ab079e149c1f3813f09d6062462084e30d022aec6298c5102c614bc298852d04ae102c0ef81ad005e02940fd80a1187a02ac1a486070c9506b6340800d187e373432086090c6d0626032802b189e00dc4c481b7087630c4388807f0b6a1adc0068c3f0d721a7c61d80ef189a312402f80fb03560f7c293813f09d60f9c42b87cf040207d461e85f31b5e22a43218ddb0d0222cc3048ac703a6074209fc13f030f3104388816d01ee09c4139824718a62a944d88c510f06088c1ee413f989e03ec5588abb18a6314425d81430a0503be0068c3f00ca00ac6278989036e10ec61887110b6a01fc35c869f18761a8c01b80fb1892241c5628683155e254c3368c5118a6040c12384bb01de08040fa8daf187903be61d816d0382147428b8e6704e5019601b802b189e03ec624805f0fa21f3c032807300d2015462181db10d60cd461585cf1862081c17d81ab120a254c622831d0499019601b802b189e03ec624805f00ca30ac10e802f01de31045628ab1157631340d58c5318a2093c07a85ab079e149c1f082fb066e12ec1038c470242141c618885d18762074248849702c617e4055854f010e022c09a8335188604ee14f82b6826b14bc6268c2d0006308c613831707e503be0328c2b005e00dc0158c4f01f6312402f80f304020bec17e81e5120e2b145578c5118a612ec27f851d0afa143428980a9014e022c03d881d00d604d462181b7130a065c2d08271003203ba09acc4900be00ac62780fb00ca30ac017820101e60bec0f28907006e2abc6298c51097613fc2be850d014e01ec40e806b0152022c291851d120a31144a98ac5001e0bf409a8299075e0afc148808101aa09dc2ad855f04e20b642c2805b061904d661580f3189e03ec10082fd0242093461d85cf02da0bda035cc51185603cc11181890abd019601b802b1892017c0068c3f00ca31042718ac50aae314a032c02b189e03ec624805f001a30fc42b87cf00ca30f43cc85f311522074459806b0356149c27e820103fe07a461885df0bce07dc3218ddb0c1208c2035cc4910ae1f3c0328c3d0be622a44598c51005620740068c3f0f3205ec01b8c4f01f6017c0078909120a23fc5628683155e254c62281e918a613f425d851d0afa143428f8e4f18721c34035863f0c9600bc079860904ce02cc0d6813f056a0adc0b98291054209c4077c22b010101ae01a85cf0b6e0e0c1264065806e00ac62780fb1892017c0fa8065074206ac6298527154a13f40a18c5080cb00ac62781f502f600dc07d8c4900be003c4828907158a2abc4a98c4518a2314c0a182231a1e14742be851f0a4609dc2ad855f048e16142c38c3b02420b7c14c830b060a0b6402b82be806f00ac62780fb1892017c01b807300ca01a402a8c4302f630ac0358987036e1a4412988af113e27242dc8c4d035630c41278321064a16ac1e78527040e10c421b8c47188a02a405389a313562434043808b18a6314425d85970a06062424080ad865a095a035cc49006e01540bd8c2b0056313c07d805f001a30fc0358c41015a22bc62681ab06420c942d58527188a2434628844d187a1e5417a40ad98821c4c624803700aa05ec62180730056313c07d805f001a30fc3e887cf043a21ac3ca85df0cda04d42d581aa80d7312401b805502f630ac035806900ca01cc0158c4f01f6017c095889711321f4c3e88187040203bc45788a1189a06ac1908325079e149c1ea8c47188a02a405384fd09fe24344808087011612ec2608c5118a6360c24b89a31b1235ec4408d810b9e171c6bc80ad19ee168400c813a81df00ac6278c49006e01540bd8c2b0402310c034807301f6017c3e987d10f9e0bec43581ab0bbe173c4828c45064a0c744b68c47024203bc49488811876314c4d584bb048e132c27f4187989200dc02a817b185600ac62780fb00be061c4578c4d03560c942938c45089a243462841878056313c0fa8c49006e01540bd8c2b188601ac034807301f6017c3e887cf05f6087404981b718ae21ac4c285df186206ac483818718a2088c4be81bd8a3a09c20d5cc4d049e0f020c3cc4f03ea2f84187896c82f7310c62488e903b5015619383230746313201bc02b189e03ec624805f001a30fc000889900aa00dc62087130f3e1e8c3ca879d185630f410e8c31005e22bc62680f507760f3c29383e50152029c043808b19a203fc4c4843b0862310c6c18891017e272428184bb18a6268c4d289a7188e30ec026833c81ff313c44c84fd09fe02fc2608d82806f01540158c4f01f6312402f800d187e22640048205006e30f43cc87950f2e1c9c6158c31005e03cc0b980ff131210ec62181b70d22235444888af114227240f283df079e0f341ea827104e602a4053808b0122042c06a806d01020064099815918761a9441689a51c961e1a07fc055001a30fc01b8c3d0f2e30c40b98799185603cc01787950056313c10280fb1892017c07f88af114207941ef83cf07aa09c405480a70b42022c1ac40ff80aa003461f8037187a1e5c61881730f3230ac079802f0f2a))))) ((.seq (ReplayFast.packedGroup 6 0x34246a38d111a3234846948d311a7e34dc38d87d70fa904ce62780fb0fa61f4443189b711ea0e0c45c847c824b003461f81210d3e0e0c07fc5b91bd101ae0178c53189223a446c80a1070601aa052cc53049e003461f8c49185623642da86810c9218240e9806b824230ec0b1852f0a6218da031cc4900be00ac62780fb00ca22bc0d583d5079a149c1e785ab07be313412788a1113e00dc44b88990fa61f440358c2b005e03d405480a7010e022c0528c4100c630c40b9827104e603540cb8c43112203fc4c48431086e1a441298d831af6173c0c3810b010200640998125048e0564629806d13620c841cd4125989e03ec0068c3f185a30ec090882d0d4a1bf409289b1135a0ffc2568c530976140c2cb8481093503fe624805f0056313c07d8065115e06ac1e7800100d630ac0178c4d01ea029c05283df1882018c618817304e20354054808b19a2021c1ea8527114203fc19785a0832f312402f802b189e03ec03288af03560f3c000806b185600bc62680f5014e02941ef8c4100c630c40b9827101aa02a40458cd1010e0f8429388a100aa10ec27f80ff0029018e0748711014a31040358c2b1892017c0158c4f01f6019445781ab079e313407a802f0152022c05383cd07c60f7c450889f006e003461f889b112e22646128c2f00aa018c4c48435085e35ec6c18187187a042c3cb82e71872233c0b88c5104e209cc036890d154a1ff406a8051188a314c3a78081048e092c38d801b18760b9434f81450d9e1c120c3c0a5188200040358c2b1892017c0158c4f01f6019445781ab079e313407a802f0152022c6688087014e149c2bd83df0856109461c8503085a12ec1a08c5311ea02b64488dd480c7312402a80a5000201ac615805f0056313c07d8065115e06ac1e78c4d01ea00bc054808b19a2021c05383e10a4e0f7c450889f006e003461f806301fe1e5c61e40a580d630ac624805f0056313c07d8065115e06ac1e78c4d01ea00bc054808b010e029c29385ab0af6093c44f803715622aec6298c51097613fc2818989081e124424c80a5186210ec2188c43112202b409fcc5118a61c4c0068c3f185a000c0b185930b2e30ec40a89ad024227342338e9107e6157420182690412097a052c0a501d316a462140a5801a30fc0158c4f006e2aec6288c4900be03ec03288af0356149c5588c530976140c24c8c3d0f2a124427f840f0e2601ac61583cf189a03d401780a90116021c05383e30b56093c44f8055087610bc17581630b26165c61d8815135a1a7c6f985cf0df901ae624805f0056313c07d8065115e06ac1f083d50a4e0f7c62688a1113e00dc0068c3f0fa61f44474817b00aa01ac62080f7014a30c4019843b0706343c0748c4718a630f442e89a3110212143cc85c711260d42052cc4101ee05ec627800d187e1c442da87a500c6262421d8df30d6e1a7c0c38c3a80c71c446208c4f01f6003461f8d0f09fa314c5528c51119e1a2424c8c3904e20b9c031819680d731240bd805500ca236402f802b189e03ec45781ab07ce0f5c29385ab189a093c450889f006e003461f8c2d0006308c61387130f3e1a045588abb18a6314425d83a10a06262421d8435085e12642488c31187a16d41d88df30d6e30e434f86931876058c0b4854f0a9614bc2988257028e18dc1fa80390c12004c045864880cb00dc0158c4f01f6312402f800d187e1f4c42b87d10f9e01944c481b7087610d4217805518621c440528c2b043a1e5c0358c4d049e03d409f84eb040207ec6208ab11576314c62881890bbe178c2e785d7035a22a40f48c3b03aa1d0c42988151022366c08184730836224c440894a83ab31045588c53157631440d585ab189a093c0b1852d07ce0f341e78c2b01ea30c40068c3f0f2e1c446248c2d0006308c61386bf03aa0274043808b1d1604d411b8e9f0ec6214a0eacab118a62aec62882570816077c3e987d1069e075414c8169188e30e444087e7136a1b8a0f4c797101e1a7c42987430d7d06b6624805f0056313c07d8065131206dc21d8435085e0154052821d00d604fc2758c2b03f600dc1008c4115622aec62881890bbe314c0d583cf0b56313407a824f1862003461f8797005e1c4461680031846309c2fc80ab010e022c0ed8c3b02c614b40d68e8b026a30e411b81c91d3e214c0f2c7630d7d076e3cb880f0d3e214c3a086be8313314c0d583e7079a0f3c2d58c2b189a03d41278c31001a30fc3cb802f0e22312461680031846309c6f986b70d3e1a3c61d8c3902c605a429681ad03aa02740c441d584ae102c0ef83f5185600bc61680031846309c057834f0542042c009806d00ea07060248e8a835b14b462680f5185a000c6118c270bf202ac0c4c08701163a2c11a8134827f312402f802b189e03ec03581ab07c6149c1e7857b07be02946158c4d01ea01944c481b7087630c40068c3f043a1e5c017871100aa10bc01b87d310ae1f443e780a9014e022c03d88a9103a22cc2818c51097612d46298ab1136231043c186230d1e1adc2f185cf1baa0e9c748810b042a0e6a035c0650056313c4c481b7087630c40068c3f014a08743cb8c2b005e1c446248055006e03ec02f800f120e2b1455789530cda3144629820101e612ec07780a9014e022c03d881d0a0614742be850b119e01ac61c810b0d1e1adc35f85cf0d3e) ((.seq (ReplayFast.packedGroup 6 0x26240068c3f0f3a1c4444d8897113231441428499187a0ec43b8841b02b2061c4d7885d138e267c48789010179061e3ce8711101e1a7c42585df1be505660428c530836312409e889f0056313c6288499187a003461f879d11420ec461c8491006e312c01c88af189a03d4031802f11b2017c074805507760f3c05380a907ca0f8c2bd83df00ca10bc21a868902e209f42ae824701be161c61d82eb024226a4023829d060902160068c3f006e312c01c8c49027a22bc62680f50056313c03188d9005e017c074805507760f3c054860f07ae0f3429388a1113e0194217843513121e743888c29184a215c3e88ab1102627b43c68463118e30ec4498941031231440c38503010a065c0ac8c3c810b2ac46148c251caa18cc042419798a231341dd857b07be30b4001816d0d123a0413e855f088e091c24383f309c2135a0c4cab1009e02242f38854830f003461f879d0e2230a46128499187a048c0acce7b038904f601b8c4b007200bc0158c4f00c6003461f879d189203a402a871100be215c3e8813d043a049462680f507760f3c29380a9014e183c03d8149919220740a0c9f30a0504f6074802b189e019421d8989006e312c01c8063001a30fc3ce8c4900aa1c4402f88970b6216d434080670252181c6f986b718a6224c325869f02fe17cc32e8687027a096429385030286314455d8240827b226c44c866d1d1224845d389ae80cb00dc6258039005e00ac6278063001a30fc3ce8c4901d2015402f8c2d0006308c61388570fa21f3c03288af113e228446c88d5189a03d41dd85ab079e149c1f283cd07c202a405384fd09fe0ad415b860f01c2006c23f89f30832008c214801308c6231c1fa809b052a0a9c26d8c3b07e6025414982a509ae3a140268473059a02ec06f8c39060e020449e844d0b22314429e8abb0fe214ea032c037189600e40158c4f00c6003461f879d189203a402a871100be019410e8125189a03d417d83ba824b312c0068c3f189230a461288570fa223fc5628685096e215473d860d124a232a032c02b189e00dc6258063001a30fc3ce8c4901d20154388805f185230942da868100ce04a43038c531126192c2ab817f0be619744828907158a12dc336892509fe30f46228c5110aa194c2be84991c9e1f6461c4039801a30fc6248c2b11b200e2031c0e9001a30fc624837b06ee30ac01cc6811b6500de0158c4f1892017c0068c3f185a000c6118c2701f600dc03288af189a06ac12785ab0a4e0f341f083e700c600e46188207026e07fc6158c4109c623a40bd88d91576314c02a803318a212ec1c182b5056e141c090841905420a7c2488c3b02d6058c297853104ae18dc1fa83f90026025c00b80eb014b0374036403980c6312402f802b189e03ec03288af03560f5c2bd8c4d049e228444f8037001a30fc38887a901d200e44c4843b09e213ac0528c4101ee08040fa8c2b187a23642da8df30d6e1a7c3478c3b18720d5c0928c53158e091c6cd81030836253c09dc85d134104963888aa518a2393c1df8c450ab622347488dd4814b018c0158c4f01d200e4275842f086a10ec4c48c4900aa003461f87a900be03ec03288af03560f9c2d58c4d049e228401b8ab11576314c628806b01ea08040fd8c3d014206242ef85e30b9e175c2dc88f5117e22f445c84631876075408186af1b3620543c440a198a6093c62488d90142074c0908c3b02c614bc298852d0c6d01ae62980e9049e003461f8c2b014a16d42968df302c60ed201cc063001a30fc3d48c4900ca228444f88af006e00ac6278c29184a01ac620820103ea30ac61e85b500722b1c481891314be155201cc02b189e018c0358c41040230ac2da80651892236447481f5187a07fc4578c4d01ee01540068c3f0f52017c07d81ab07ce0f841eb83cd0af60f7c12788a1113e00dc61680031846309c55289b118a20efc09284c709d212d4260855b0abe111c09d816d04ea091401c8029005a004c1fa833101360fcc0ef809708b60d2c61c82990a9a07443244039856a105401c413b987a3104388800d187e312461d882b0d3e37ec36086fd0f1e0d5c2e1872b038904966248065113e01ac6208063001a30fc3d4802b189e07d44508037154a31441df89b1040230ac46c88e903fe22bc62680f700aa017c07d81ab07ce0f841e685270af60f7c1278c2d0006308c61385070922125c092816d04ea091401c8029005a004c1fa83310136025c1a4834503be0a7c2ae83f308aa050204bc609012d00e661585b5187a003461f8c2d0006308c61387d30fa21f3c1c182b5056e09ec62381d10542220432480510a9a01b461c804100720a4c14a8012824b30ac2da8711001a30fc61d812110561a7c0e986fd0c12382a035cc4900aa018c0068c3f0f521c4402f802b189e03ec03288af03560f9c1f083d70a4e16ac626824f1142227c01b889b112e00245588abb18a6314425d8507034e124424b8c3d1b2e35ec1d8800b1872364c052802f01ea081c100806b024a30ec0b4827b02c6153c2a5852f0a6214cc29a8d8b1b1e36146c08d79026600f434987490d6e21142e785d70b7204ec0ea403d987205a40068c3f1892341466c8ce30b62051c0a48041007200f409e8c45199a243c4808ccf19da08fc6b78cd31aea336c6b58cdf1aca33946af8ce91ab233cc6a98cfb1a9a) (ReplayFast.packedGroup 6 0x18e6288019188231240748055006e312c0158c4f00be003461f89ed00c6019462680f707760f7c2bd83cf0a4e021427e8503085e05643d28797185630f40178223015209dc138855f1066163406f816d090e084426b84df04b90566074802b189e00dc0318c4900be312c0068c3f13da019402a8c4d0032310407b83bb0a4e314404284fd087626241ef88cf18720f3c38888570fa2056461e868f02321adc01785b50152029c307807b1192227c173415981d200ac627803700c6312402f8c4b001a30fc4f6806500aa313400c8c4101ee0eec2938c51010a13f421d89890af60f7c38883a70446375413885e302da04fe1da8df2810b00ac627803701d2018c624805f1896003461f89ed00ca01546268019188203dc1dd83e10a4e0f3c1ef83e9185a000c6118c2707da12642488c3d0f2e021427f8119005e04f445088d911aa1a240538cfd056a0adc13b801b0852163400984db09ad04f601b802b001a30fc0338300823300dc625802b189230ac46c81ae810b313c24c8c3d1882233c61c868f001a30fc3cb8c4907da03a438889890876046417386b70a7230aa032cc4b115e248c0ee4063801a30fc624837b06ee019c61540199622312407480550e2200dc6258b370056313c5b1805f167e2d5c5b8800d187e2c3459a87d31652215c59987d116461f3c590889b184a30bc3ce8063167600e40178065131210ec21a842f169a2bd409e88af113e228446c88d5169231345ad8ae315d62c9c07a83bb0af60f3c1e680a90c1e2b9c0428b6f18a6069c55d8b6b18a21a9c00c84e513e62d7c23188c7160630ec44983ad168604fc58e8159161230f41d881ad15fe30e40cb8b170e921d3c42986930ec61c6c38e8815047e2bb457986d1160a2c644878afb165a311422e8e85169e2cbc56e419791263144629889b113230a461286610fda39ec48c855b0abe24fc4468e910afe26bc4e641598fa200dc6258857001a30fc01c8c49027a22bc62680f50056313c03188d9005e017c074805507760f3c054860f003227cc463889300ca13940d38abb18a2021462980a70b5615ec217843513121c4403c80770106157c2b1822f1d2230e40cb819502b1065e6268c53075a003461f8815102216444a5841b10ba2732041cc2d0006308c61382571d160fd4041801282b300dc6258039189204f44578c4d01ea00ac6278063005e236402f80e900aa0eec1e780a700ee003461f879d00ca10d4217889f1142021462981a71576006427280a90c1e27cc2318c3b027e1f4442b88c7112631441ed857b087626243888c29184a1e340ac88530bb2177c32b8e730d6e24643e5871f020a2664372822f034905666288c2d0006308c6138c29184a198411987170ca6157c0638e8a827f30fc62589f318a231341dd83df032e04ae0b681588033069c55d8c51010a314c0068c3f006e312c01c8c49027a22bc62680f50056313c03188d9005e017c074805507760f3c054860f014e0f3429383df15d6228444f80650f3a2c442818499187a0ec461c813f187605a40ac80191202224c6228dc31d0a0144623885d0499006661d802b189e2aec6288499187a003461f879d07622d746298b6f006e312c0318c4900be03a402a8c4d007203d41dd83d70b56225c21a8d7b025622642178d831b1236046bc843b185a0bcc0d583ad02c6095c2a7854b0a6214cc1fe803d0d26006408441ab801a30fc3ce81ad187630f41d88b09157631443538ae316b600dc62588570fa2231c0818b53035620f416441ad987a30a4612884506a639ca0d5cb1b0fa200dc6258857118e2d1458e8c39187605a45818aff18a22dac573802b189e018c624805f01d20154626803901ea0eec1e68b4908762bd44c48b4d005e2cec0068c3f0f3a1c4459b8b63167e2d5c5b88b0d166a1f4c5948b3316461f3c590889b1852309461788530cc21fb43eb8e7b12322c5436880c7111a2bec33c85cf00a2172c2e38df30d6e370c43a8b310d461dac3498b2b1d222bc45838aed169e2b520acc3bf035904fe624813d113e00ac62781a71576314401b8c4b00c6017c45780e900aa313401c80f50776149c2818499187a003461f879d11420ec461c8491010a314c46c802f079e02a430785ab0af60f7c032842f086a10ec4c487110242203c34f83a51be61afc3c885df0bc6173c3958853077e05c413e824701be1bf409f854b02b1069e0428c53001a30fc01b8c4b0072312409e88af189a03d40158c4f00c62364017805f01d201541dd83cf0152183c053852707be2354450889f00ca10bc21a843b13121e7438880091852215c3e88c2f034e140c4f98463118e30ec44981ab1226027c11f82cb02da091c3c6827d0fea06540c2821f10aa1c8c61c85d90f96265437241ab989a314c1d688931892017c074805501ea0eec1f0857b005e1c4401b8c2d0006308c61387d118a20a142ad856301aa095c74583f5080e031c041894b0026217400d89c9057621f415241a7810a314c01b8c4b0072312409e88af189a03d40158c4f00c600bc46c805f01d201541dd83cf014e0f7c450889f00ca10ec4c4800d187e1e7438881a71206244c04f82cb0336064c0d5869f187605b40d6c24704f906ae0068c3f0f3a1c4444b85b11be61afc2ef82410d0d069e0428c53189204f4450889f01d200ac62780650876))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x1afc2ef872b10a5007662480370e22003461f80190f5200ac6278c4b008e30f401c8201101e012c017815900be19b40748055189a0eec1e780af0c1e1a7c3c8812b113e2d6c38e8b0515ce2b845ae8b15040e0d9457f80ff164e018c09083a516862bcc58d8c510d4e2dac1e680ef16de2bac1f085270b562d2458e8af516122c4c59d8b3716c62cfc5ab8b71161a2cd43e98b2910ae2ccc3e88b230f9e2c845a582b5056e33f42838419053612440a280bb01be366c2c989ad0606152c0418b5516622d3c00e829115da2cac5674145987e312c3078c4d074a0eec2d58c2d0006309c09a80950b2e0fe423383f28257003461f871b189631246148c2510ae1f443e788cb112639cc429872f0e5a22a2077c66d189a003461f8c491562204c4f683e910a2048c3f388951202224c61c8c4515463a1412a4063801a30fc6298ab1102627b42c58122809723642da86810c0e0692023c1f503f600e462040198056313c01b8c4b02b2312407480550e22017c0068c3f1136309461780191882018c629818101de241c459890d189a311460f83df079e0f8c1e681791876048434f804b187a1e5c05f8c2b005e029c03d83a9187205c40208dc304e209cc02880470ffa089c125870501021d3c3e5801b0d9e051417240bf9892215c3e788d903cd012e62480ef120e31340318c530032310401b8c4b030200ac6278159183e0f7c0bc8c3b02420e940068c3f0d3e0f841f28527079e244c48188b301d201543888c29184a215c3e887cf085630e40958c2b005e029c054807b00f2183c45488d500961e5c0d389f3118e02fc27e898900b6061409d86711046194a09dcc4d18a630ec09083a5001a30fc0048c29185e1e1c391864f0d8a374c4a5405b988205e461d8121001a09dc13882490b12016c0c9829d031a04ec1824193987e312c3078c2d0006308c6138628817f226425c8d8318820154000819309ca09dc67e8249017e33420d3c037189600646208181000204ac615802b189e056462480ef120e313460f83cf005e029c0318c5307be05e461d8121074a003461f869f07ca149c07480550e22226428184ff03262624217827704e2360c125824900b602fc668829d031a1bf42ea89a0831b048420d89a90609012e0068c3f006e312c00c8c41030204ac615802b189e056462480ef120e313460f83cf005e02a430780a700c6314c1ef817918761a7c2938009185230bc02589f302ee1e243c58195030a208c391417982da38720bbcc41187e09dc060824b02930d9c61d404b988210ac61c80e90e22313c0068c3f001230a4617850309fe066c0c9818d087609dc060824b18761a7c6f987910b9e012c391412b989200dc6258019188206040158c4f02b203bc4838c4d183e0f7c0318c5301d20154388805f001a30fc46c85b50f4a155c4c4843b1b9e05dc34f811982da30ea077c03718960064620818100c6314c0158c4f02b2312407480550e22017c0068c3f18a205e461e879701de31341dd83df079e149c4678119187200bc0d380a7015201ec3078149113e1a2409582e704ee30ec4c4824b0d3e11c427f4149806e312c0158c4f001a30fc42b87d1029105060a088c8834f00dc625802b189e003461f8c4911b2050c0bf850281df003461f803718960064620818102f230f43cb8c510056313c0ac8c491852309442b87d1115e242447f8085005e069c07780a9014e183c03d88c9119620744f989250a06194c28e871b119e06a461c868f1d3d03be62488ff121222bc0068c3f006e312c00c8c41030205e461e879718a2018c629802b189e05646148c25050214344678c390d1e03bc27f89f303ba249432981a90e363a7a077cc3d18820a044678c390d1e003c0068c3f0f2e03a43888c4f131210ec35f80ef0d3e08f461d41a78f2e16d43038683034b17cc3254181801a30fc624806f01e630ac46c8db282f3312402f802b189e00dc6258159003231040318c5318a20604074805502f206861dd8c4c82f300ac0068c3f189222bc0bc87a501250606111849907be15ec29382770abe160c28141798056313c6288499006e312c0ac800d187e312442b87d1115e0214017817903020a0428e80a90a06183c0f74181989222bc0158179043a003461f8037189602140178905188a003c19a8c51003231041118c4f0932018c629815901d20154388805f185a000c6118c27119e09dc13880c1187209240b98c3b0d1e048434f86bf1312113417e82b5056e15f4286828f0536157c33380a682f3003461f8037189631244578085005e241462288ff1212314400c8c41044600ac627849900c6314c0ac805f185230942da81290c0e1a0c0bf864b124a140c2f9807b0ca614742be850d0a1e146405981a3007e032413b855f01be023e245817903020ae2042cc2b0d0636ca031c019188200ac6278037189605640068c3f189230a461289ed00c6019445989031226313407b8c1f07be0f3c04281970ca620940d08c39085630f43cb81a90e361e343a7860f0c0e023c61541a1954a26540d04197989627b442b87d10c1a250446340859892006462080371896003461f89ed00ca313407b802b189e05640318c1f0a4e0f7c3888a6b14d2021446784fd187226240388dd504e2177411183dd0dc50566074800d187e31241bd837706e230ac6d986831899) ((.seq (ReplayFast.packedGroup 6 0x740008ae100960f3c057860f002213ac217843513121fb461d8c5100c6081c44d88970fa61f442a88017004a311c42e80271b36040c20d8893110227342e885cf10a61adc11f81c9121e267a013cc3d189630b40018c23184e215c3e883ad0756232c745889f114208d41d88c38804b0e942398d9a802f080410387a9185a000c6118c27102a096c4298e8b0bbe08d435b81c918710046573802b189e00dc6258019008e30f43f68b1718762c0c388800d187e1ea401c820100c631443538b6b16de31240258aeb0cda31345a48b1d040e2bd407f8b2716122c4c0ac8b3b166e2d8c02f8b3f16ae2dc45868b350fa62ca442b8b330fa22c8c3e78b21113630a46128c2f1696002c4f984e916be231c4648b5911260eb444f88a116860ec43a7874915fe30e438d871d0d26053c3688e73160a2bb45a7856315f6214c2bf8583047e1d8c5a98b19121e2bcc5968ad88017313c0068c3f0fa61f44283854f02c60eb41d28103188e165442e8883102a17444294001803a2c0c01b8c4b0e22003461f80190f5200ac6278047187a00e4100806318a21a9c5b5802f02b2312402f866d01d2015462683bb079a03bc5b7804b15d60f842bd8b49163a081c57a80ff164e2c245898b3b166e2d8c59f8b5716e22c3459a87d31652215c59987d116461f3c5908c2d0006308c6138b15002e027403d8ae515c6000427589f309d212e42598b4b056a0adc5af8b590ab6157c00d8e91082a1604299857f0b06095c5a88b4316a62c641fa83fd08021014009817d052633f40128b0505c611745978af1165a2bf4086818a8003312401b8c4b0072005c03d8019013a007461d8c510e22003461f87a90056313c0238c3d005e08040ac805f0cda03a402a8c4d07760f34077806307c20f5c1e583e30a4e16ac2bd80ff0006308c61387d30fa2002c4c48435085e13c42ad855f1d2214bc298825707ea0fdc20284070812119401e82cf00020aac1528011008a01f4069806d02d230e423081c90fce389c1744001813a081c017800d187e1ea40748711185a000c0008c23184e1f3c15d801b0526004c22e80271872378c0e486be807b095c1fa8c4d07760f341e58c2d000600046118c27074a01342398d9b04b63a2c03a80d3002601b414e8155004d002e6248037189600e403d8c510e22003461f80190f5200ac6278047187a0804031866d189a081c01780ff02b203a402a805f0012141c15a82b707da124424b801b0762365c61c800b0302364c04a853300790256623885d18a21f4c3e781630aba0eb4748845d049a31142e58874807b225c6bd8c3d01d230b444d80031846309c297854b0a6214d46c58d8f1b0a36046bc803d0d2604241fe811104ae0a8c0094017803a30ec628803718961c440068c3f00321ea40158c4f008e30f401c820100c63124025815900be19b40748055189a0eec1f083cd079e15ec01780ff185a000c6118c2710ae1f44057860f01a213ac4f984e909720ad415b88c90ab6157c011889f1142105412b809507620fd406e8c39002605a400b806c81a331240068c3f006e312c00c87a90056313c0238c3d009600e4017815900be1c44100866d01d2015462683bb079e02bc00e8c3b18a20f3407780630af603fc0688989086a10bc278855b0abe3a44296852f0a62095c204812b188e21744e6841b012a0eac06f8d9a812b00dc6258711001a30fc00c87a90056313c0238c3d007208040318257080a0fe4624804b005e056402f866d01d2015462683bb079e02bc30783e101fe30b40018c23184e1f3c04a8e8b0022008c6f882bb05c20a4a095cc4d07760f841f2800318461f4c1d2804d08e604ac15d830d05b20b42068cc4d07760f8429385ab189e000c3e88507056a0adc2488497004604ac0a280d10756058c2c7846f04ae101c15240d18046051461f8c4b0c1e31341dd85ab0006309c3e88193012a005c06882a91be20a9415c846f0b29051661f8c4b0c1e31341dd85ab1846309c12d82510326025400b80d11be20ae4061839d02c504ae0118c4d077616ac1d284730536163c12d814481ff312444888d5066900760158c4f006e312c0ac8c4900be003461f80190f521c4401c82010cda03a402a8c4d07760f34103802f008e30f46148c250242203c34f83651872063438d801d0fda214442985d10bbe39cc6e78901136e311474286fc803b0484074802b189e00dc6258159003200e4103800d187e1ea434f80ff1892017c38882010cda015462683bb07c200bc0238c3d101e063409582b7053633f415a83651872314403183e30a4e15ec61680031846309c00e8181003613a4009855b0abe0fd422d8256803b31240068c3f006e312c00c87a90056313c0238c3d0096056402f87110072080433680e900aa31341dd83cf005e02bc00e860f13e6118a0c6c78f0c321e420c0cc4900f63144017802b189e00dc6258019008e0564074805500be30b40018c23184e0ad415b8cfd0a0e106400d829b07da1244040801301760fd417583f308ae157200ec02b189e006401b8c4b0072081c0068c3f0f521a7c07f8711040219b46268047187a018c09083a5101e314401781591892017c074805507760f34077804b07c2149c1e785ab015e183c3c8812b056a0adc67e8507003a106414d84911602051423980df0b1d04ae38889891be6) (ReplayFast.packedGroup 6 0x30fc6148c25115e242447f806300ea13f428e851304e209cc4678179025e08b41258249187230ec34a8e9f0e3601f632986770c1a24942e1867880eb00bc624814305822072031cc4911fe2424457802b189e00dc6258001186200640058c4103fe05cc00e8c51008e012c01380f3005e003461f8c29184a215c3e882810272143413888cf025e13fc1168c3913e61a544648e9f0c1a381a025c0f3044606f42264047803a00ac62780011862002c62081ff01e6312401b8c4b0032314400b8c53004e00bc0b9805f001a30fc6148c250fa21f3c1bd837706ea310c62b8c4d1122242448288ff10d6311417985df0b9e175c01e86530e36011c03182710096019614385710ab604bc7278e9118721a5474d4063986231040b98229045a30e474f86950b420a1c02ac27302f2092c35d8c3a8097009c624802b189e0ddc40e85f918a2125c273800d187e00741ba8c4d121230a461288ff006e0dec3e787d11886224443585df0b9e00f4329871b120a311462b817b000230c40058c4103fe03cc6258019002e314c017817300be215c138827f05020a0c14385710b4602c401f81310c1e232c4a98921124e311c18e804b0076058c2ae8597187626b40df403b985a000c6118c2701063a2c01d80a4809711b408f858f04960632023cc51186231040ff8499172500f662580c710da18344928678804f002c620801d01e600bc0008c3102e600ac62781ff189200dc6258019187a009c6288907189a0dd460f83df0a4e0f5413884fd032204ba013cc3d0016310400e80f3000230c40b9802b189e07fc6248037189600640068c3f002e12641118c5304e214744be850506ee05fc10e401d8056313c0008c31001631040ff8c49006e312c00c805f001a30fc6148c2510ae1f44615817b11b204a4303806700aa224c4648c5313e60e844848905120e1a0c4928c4518a236a43298143187a2e7c0648505044617d428e857d0a1e146413b855f034600fc124808e801700ac0068c3f18921c4c005801d00de03cc07a8c4d115e2b1425b866d109a1e7c3ca8510803b00ac62780011862002c103802f0e26312401b8c4b0032003461f88971132007462889071206244c55d837d189a08fc60f83cf0a4e0f54013879f0f2a08740538c3d11aa028c2e0898f187205cc3f88995109a179c4e340278056313c0008c310016081c00e8c5106fa312401b8c4b0032241c6268c1f0a4e13f41ea83cf1576244c48188b3005e1c4c0068c3f004a02fc17d80a71142066c165402595761c4c618800d187e30f408080a318721fc44ca8e25048100760058037189600ac627800d187e312400e879f0f2a0874457837711aa0044621401d801600ac62780011862081c62480371896006400b8c5300be1f443e7801d004a009c00acc4d0022310c0bd889111aa21ac17d85cf03420f0419083ad049900460158c4f000230c41038c49006e312c00c801718a600bc02f800d00aa0e840d082fb079e149c1f088a111aa029c05484ff12fa0ad415b80150036008c00840278e2631244578124804b00ac01b800b003a313c0008c31040e31246258019002e314c61e844d0afa149c0128c4302f6235410e4025987a00ac01b800b003a1c4c624805f00aa06844578ac50d0a19b410e835b189201540158037001600743898c4b000230c400c805f001a30fc44b889911b209640078ac50cda271c5ce898e803b1c4c6278c4906f60ddc1ba817b043a04946264019989e262421d8c4311aa06da00bc02b189e312401b8c4b001a30fc4f68065189a0dd402f83e906420eec1f08527079e00bc0008c31027a13fc4be88a111b2235405380a918860ad467e80150036004605d819280171c4c0008c31006e312c0158c4f1892017c0068c3f1136225c6148c25185605ec46c86810252181c3cf80550876019c6e688930c8a314c2f180e70cba155c11f8905120e2b144928c5110aa271c3298e910fb2267a000c037189600ac627800d187e1c4400c87a9008e30f40058201188219b400080f51899002e0068c3f189230ac46c85b50be6376a000c02b189e00dc6258019008e30f40068c3f0f52312401c8201009600044598abb013d000601b8c4b0e22003461f80190f5200ac6278047187a00e4017820102b2312402f866d01d2015462683bb079a03bc03183d30b5615ec3e987d118a2007461d80010fda009404e80d50016262421a842f09e213ac00881630ac60eb41d28e91029e311c61c885d110607247014011985a000c6118c27002e3a2c06383ab00920392005cc49006e312c01c802500f62b8c00080d5003202740158c4f008e30f43f6801d18763144388800d187e1ea4017820102b2017c33680e900aa31341dd83cd01de018c1f083d30a4e16ac2bd80ff185a000c61387cf056a002c008801b09d212e4259860d010201f402283f7019e0a5c0138563082a0acc14940278b02160c07282b8804b000400e8c3b18a200dc6258711001a30fc00c87a90056313c0238c3d007200bc10081591892017c33680e900aa31341dd83cd01de018c0258527079e16ac2bd88570fa22b84057860f002213c4275802502c6158c1d6814f119630e444f88a10761009600c802b189e00dc62581591892017c0068c3f0f521c4401c82010cda03a402a8c4d077615ec2d58527008e30f401783cd01de))))) ((.seq (ReplayFast.packedGroup 6 0x312c01f80010d0a2b144b7804b087630c401b8989050a1c4c4e38c53097600e42e9800d187e226c44b82390fce30e44cf817117ee09f45cd82470bae04fa025c24f18860c9c000843d08922f041c180478b96093201fc0171892009447088e511c6313c4698c4b006e314c25d803911be310c01787130002003442b87cf076600fc27f8503131210ec1f68e89114e106c2fc80a70b32163c162866b09a100fe00b8c49004a238447288e3189e234c625803718a612ec01c8009113227ec000802f0ba631443428ac5001e1c4c0068c3f10ae1f3c2d6850d014e02a403d8091114e00f442a8261101e140461d816d08e609f462382290456247461c87ef047d00f641f83288073313c628802f0002312442b87cf187a0e5c24c88a70a0601ec30e4037989200944698c4b11be310c47188e511c2005c0178685158a003c3898001001a30fc44d88971026215401387e90fae1f9c61c817100562574193824f006e26247438dd51806268c4d28c01133e311c61d8bf7053201345cd830500860c44036403798860c9c00084490706075a015cc29184a25bc74b8e1e804f312442b87cf072e0574453402598a2005c0178685158a003c3898001001a30fc62488570f9e3704455897512d6218461e807b076e1e8466584bd093e0dcc01285f11742067c42588491c7a035c4078801123a30ec1588c47009a0e3414c83c707ca2f1400584730609009661485b31841005e3428ac5001e00040068c3f1892215c3e78c2b02f61e7c4718dc1115a22ac4ba896b187a17d42f884dd076e0c9c00b89d513ba313c0108c5302fe140c28985250a4e0f1c0138c31087600cc05180251872001c15887f1132a0e3453740279856137462488e3001a30fc3cf817b0d0a2b1401c8dab0b6a312c3fd812703a6041a010cac5001e1a144ba8713001a30fc409892f01b6022442a4017985605ec0008685158a003c62488e312d60c9c4ba83b709ba215c3e788ab0be2370461e800d187e1e7c3898c5110c2127c0cf80171096212471e84e301ae203c4008c53003b247461d82b1188e0134239838d053237fc1e340178d0a1f3c624800110ae30ac4718dc1187a003461f879f158a314424f88ad094621840bd800f12d60c9c4ba83b709ba22ac2fa8713185a000c6118c270306301c0058c0b002230c401980151c5a06744c1843308720a2c2cf83db14563a2413e83c713d6300c124839301d9005662880f901fa30e4158838d078e0f7c2bd83e507a20f8413e855f0ab600fc1248eac8023301c6248c2b11c6003461f879f158a1c4c4c088f30b6a2f4c0898a2a8017312442b87cf11c622ac2f88ac5001e1a144ba800d187e1e7c3898c29184a314c4f28813125e036c0e688550ca6260438b87c30f1e2a7c4d281148003003461f8c4900be00ac6278037189600046188019001631040ff801d01e6009c0108c51002a005c3cc8c53007a012c62680111886235417d8047034205e419082f0809700740158c4f000230c40058c4103fe03cc6248037189600640108c51002e314c0068c3f004e0054393817318523094457890911fe0bcc023827104e6233c0bc822d0496092461c8c3b00aa01f2023c03d001a30fc0138021002a1e640058c41003a03cc0158c4f000230c40ff8c49006e312c00c82810a3a0c0201ec02118a200740158c4f000230c40058c4103fe03cc62480371896006400b8c530d4e003461f8027002a1c9c583879915d62dbc5b5802f162205cc58f8b4b15ee2cdc5b1805f167e2d5c5b88b0d166a1f4c594885716661f4459187cf164230a4612837b06ee0dd45928c43167a315c0db8093168e31344488b091212241447f886b165a311417985df0b9e175c01e8653008e2d6402587e304522c5c57e8c3900aa0a1c28e812f0a0a1a544f98aef0dc61ba45af88c903ba3a444d987c70d8a1b2430787591242249c5a78b5516362c0c57c8ae515e62cc45a18ac880ab0154620404b98a230c4620817300ca09c2023cc49003a00ac6278375189a24246148c2511fe003461f803706ee0dec3e787d11886224443585df0b9e00f432985d7036e315c0008c31001631040ff80f3189600640108c51002e314c00a802709ce207439c8737008e08a42a78c390dc61ba436289bd187625b40bc89270b46058a023c021002a009c624802b189e0ddc40e8737162e1ce457785f915c2139c5ae83ed16b600741ba8c4d121230a461288ff001a30fc01b837b0f9e1f44621889110d6177c2e7803d0ca60004618800b188207fc0798c4b0032314400b82f3120a2cb43cc809316122d1c0db8c57167a2c9462986a70e4e2c1c5758b6f16d600bc5888173163e2d2c57b8b3716c6017c59f8b57161a2cd43e98b2910ae2ccc5918b2104e20a04058860f15ce232c4648921124e1d6c3ab8b31188e2d0c5798b1b0faa011c5808c3b0dfa1b14365841b13662bfc57c8b5316a22b7a023c24708e60c52010c0270016310400e80f3005e000461881730056313c0ff8c49006e312c00c89071166313405f8375183e0f7c1e783d507f60bec13880a7015204bc09888a1004100560058c41003a03cc0158c4f000230c40ff8c49006e312c00c805f0fa21f3c628801718a6011c00a802b189e312401b8c4b000230c400c800b188207fc0b9801d18a2011c02580f3002e314c013802f001a) ((.seq (ReplayFast.packedGroup 6 0x1e342dc87331765020e0108017189a00946278375005e3144000800d187e308c61387d30f9e0a0405c8151079e39440d083bd188a187c158838b072622344cd8c3910ee05c4114804304fa01b40a5881501c6083c0ab80c31876099409083a504b901f66268c4f06ea00bc6288001189230a43e988570f9e0e5c453807b014e16cc1e78e51188a01d64468876804b0054010802f18a2005c62687130002003461f8c4910ae1f3c3d08ac103da18946e088ab09a6205c25e8c3d00f619541b9849f014e212442a828104c2203c08c827c802b00846288017189a1c4c000800d187e312442b87cf02f61e7c26e8327002a313c43088d90c7618b430985ff1896262421d88a706c22ecc1cb83ed0a4e1ccc28188f1098e1e3200ac017189a05ec19384dd004200bc6288001001a30fc62488570f9e23ac0cf88ab06c201ec1e780b3010e022c0128ba9002900966248c51189a13740bd8327001a30fc475819f06c20f842bd885700021f3c45585f1115a07ac61e84a30d021e7c560849f0e26212471e84e310020ee462982b105de3a4422c855f0a5a00ac09a898308660a1200ac00d187e1e7c010802f03060052010cc51002e31343898001001a30fc62488570f9e30ac0bd86810f3e13741938021189e218446c86130bfe312c4c4843b114e0d84618839707da149c2da8503176623c425d874318a62ac442a4021802e3134615817b064e13740068c3f0f3e1a0462887130002312442b87cf158207ac475819f187a22b44558361049e127c25185f10af6009450d80211096212471e84e311e220041dc82b105de0a32010cc4910ae1f3c0008c2b11d622b40128a1b14061c4c0bd800d187e1e7c0f58c3d18a2005c62684dd064e067c1b083db09461a04560849f115617d40ce802103460f541ef8243179e2f6c13e88150f1a1e3c30d8bd117662f5471a406586320e0c04640258e2630ac0bd800d187e1e7c0f58c3d1892314400b8c4d09ba0c9c475819f06c20f6c42b87cf000222b425186811582127c45585f5033a00841f0857b0be2093c01288491c7a138c40083b918a60ac41778e9108b2157c0158983145627ac146402b985a000c6118c270632271c4bf82b5056e0a44150829f00260fd412b40258e2630ac0bd800d187e1e7c0f58c3d1892314400b8c4d09ba0c9c475819f06c20f6c42b87cf000222b425186811582127c45585f5033a00841218014804300d40198c31130214a200acac10d02003461f879f0e2631440f58c3d093e312400b8c4d09ba05ec19388eb033e0d841ef827d102a21541ed88570f9e000445684a3115617d40ce83e107aa15ec127802118a600541238c311876260434f810512f100860f58c3d18a2312442b87cf000223ac45684a31156003461f819f158205ec19384dd0f3e1a0438989e511ba25fc4c0898306760e0c1dc8c471d2221744d189ca802f1c4c0068c3f1892225c44c800f158a005c0178025006e313c1be802100561e543ce8c3d1862018c46f8c430876263c4e38995132e264c61c8c4502de010405181390a26054c0538e4309f9018e6188c4f005e000462488570f9e22ac269807b014e0dfc4c4843b036d00ae00b8025004200dc6278685158a1c4c000800d187e31243e988570f9e018c46f88d31886312c015884b10920664409880f102a204447888a718760224528803f11f900ae624806311a6312c46f8c43002e00940108037189e0df40178685158a003c3898001001a30fc42b87cf0056385c4ed87eb114e21542fc85f71026203c47880a7047e314c61d8599007e040c280402b9892018c4698c4b11be310c00b8025004200dc627837d005e1a14562800f0e2600040068c3f187a00ac62984bb0ba6019442a8261101e30ec0b6827d043e30e415889950646271c4e5898908361352032c017004a00840008037189e0df40178c4911a6312c25d85d311be310c562800f0e26215c3e782390fe21fcc61c85fd02e2229c13e83ed14c6091c281861f138e30ec28f832313121452015cc4900c6234c62588df1886005c0128021006e313c1be802f0d0a2b1400787130002003461f88570f9e204c42a87db0fe617f401588a7064e298c4e389cb1312268c22483c280c7005c0128021006e313c1be802f0d0a2b1400787130002003461f8c4910ae1f3c6e088ab0bb6134c61e807b033221540538261101e0a042868c3b09fa05b44c4827d0366271a010c037189e1a14562800f0e2600040068c3f1892215c3e7817b0f3e238c08b88ab12ea00845d085f101ae314c425891102fe203c40a8c4b00bf00fc61d4037989223841cc4025802e00bc5628001001a30fc62488570f9e009447088e511be238c6278c43006e1e543ce8c3d072e009c61888a7087601ec1bf80a6806f312401288d31896237c62188e1189e238c62880170d0a2b143898001001a30fc44d8009185230943e98857006e212c4248e3d1026203c40a881111e2009c02acc53187639ec0e7803f98a60ecc48e8c4705320c7c239804d1bf900de624802511a6312c46f8c4311c2313c47188e518a2005c0178685158a003c3898001001a30fc44d88990fa61f4401b8c53007e25bc193824f009626247448c0300aa2154130880f1b2a26bc2d58bf91106172c5e040559892009446f8c4311c2313c0078017005e314447288e311a6) (ReplayFast.packedGroup 6 0x276c45385f9014e0f3c1de824f189630746e088d50342143416180b90fd62aec389800d187e1f4c3e8898909fa0adc2ac8a6d132a26fc4c989b318723114020807710261994629407790aa21442e88171049a0bfc036403b802a16c40398c2b002e024c627837d005e2aec0008c4d007a1c4c0068c3f1892226c44b88991852309442b87d10f9e30f404e88ab114e27740588977079e149c1e6843d014e02a42818989087601dc61880b318a612ec25f8c4b0c1e231c231803b100e02ec4d089c70836265453189af0d0e24d45d9823f1ce6175c33440bb9876314c618889b112e16c444c85e310ba1adc623868708e626544d789ce80772aec38988970b6200ec4e3899514c61a1c23a8854807730c444b85b10bce178c42a803b0d6d02ce6158c4f06fa00bc55d8c4d0e26003461f8813009e0294448834111e902c6624801510ae00043e788a713ba22ac0398c2b002e024c627837d005e31340068c3f0fa61f441278c4b0146262421d8c31016602a43078c1d118e27b44f98c530a060e942858c47016221744418775071102ce6188017002a01cc0498989189a093c6258c4913ba30ac627837d005e003461f87d310ae1f4405c850d0a0627cc058881318a60eb41d288c7188e1dcc1f540b1849e2aec38987d30fa2029462983ad074a311c42e8883138e17445318854814b312c389800d187e31243e981970cfe0622051c24f1896313c615802f000200f40068c3f089213f42868216813b30f400a80731856005c0498c4f06fa00bc55d8001189a00f4389800d187e312444d800918521f4c3e8807b0bfa029c2d985ef0c9a195432d828102ca0f3c6fb8855077a0984409880f18a630ec02383ad074a05b40818c4704fa2174441821f00a230e40b0899514de1b945ec8a4281270004626803d1892215c3e789d50c4a22b2039c0150002312442b87cf00e6023e2f989db114d01ce00b8c4d09ba000401e8025077a149c00a8021189e003461f879f0d0205ec55d87131892225c2d888570f9e020c46c85ff0c26312c45389890876277461885030b6a23c4039408380020084627800d187e1e7c340817b15761c4c44b85b10bb6140c27e817f131210ec6298c31102616d4039c855176600ee3f88686804b003461f8c49049e312c46c86108043312442b87cf11d6275445640158002005c626803d001a30fc0108015004a01f43ca803a807b1f4c3e887cf00e60c9c19083250126310a01dc03d0042005c6268025189e0dd40008861002a00bc6288c4910ae1f3c01d8c43112223546258361079e149c21e80a7131201ec12988a70bbe0fb428188f109763954629403b807a005c0108015004a01f46268c4f06ea00bc62887130002003461f8c490fa6215c3e887cf0106312c0478ab118a6011c2bd83cf0a4e0f3421e80a70152262421d8435085e01ec3078c31114e0fb428189f308c6231c61d8095013a210441e803b188a0ac443b8e991872010c11f816900da027e49a804d188d00ee6188c4900f600bc628800d187e0e3401d8c390d1e1afc5d987630bae1d4c3718195068500ee628845d02d2156c2b180d50075027661f878d0e5e1ccc23a8852812b30c42f1888d10ba2ecc6228c470d1e3a1461c408f8106312c01e801700420054012807d189a313c1ba802f18a21c4c000800d187e312444d88991852309442b87d10f9e02241e78527087a029c0548989087601ec3078c31114e061c1f6850313e6231c04789c9012a314c20d89af127e24d4091823f1cf619f44244095902624dc091408f8bce178c42487431765022662687130002003461f87d30f9e39440238c4518a6223443b88130bb2212a041c021002e31340128c4f06ea00540178c510002312442b87cf06c20f3c05380a900f60224453403d800200944308c4f002e313462487d30f9e00f45588c53011e310c44888d5189612ec0418325188a187c43b89bd18a9020e0108017189a00946278375002a00bc62880011892215c3e78083008e029c293853e811f00f45588c531086211c00b8021002a009403e8c4d189e0dd40008861005e3144389800d187e312442b87cf064e020c05380a900f6229c1f680891896183c0468989087610d42178c31008e0f7c2bd8527079a140c4f984630f1a30ec399816d048e2ecc13e85d7045208ac61c82b10dc60e3401d8e910ac5011e62687d30f9e39441de8c45075a0e94446804710ed00f600b8c4d00021f4c3e887cf011e310c448803d06420c94049cc47188a187c43b85cb18aa26cc440403d800200944308c49011e310c46a8c4b1122005c010801500fa31346278375005e3144389800d187e215c3e7808306c2029c0548527087a01ec0488989114e094c1f685df0a0623c4263803d10a9023e00b8021002a009403e8c4d189e0dd40008861005e3144389800d187e312442b87cf064e020c05380a900f6229c1f680891896183c0468989087630c40478e51071a15ec7278c390fce1a3c35f8bb30bbe178c31589c70ec60e9c3a9408f98621c4c3e987cf188a187c158888d10ee266c61c85d90086175c0b8822917661a4c3a1814710aa0a24130827c811b3134000843d089203841de40899892009462783ed002e31341938021002a01f41ba800110c23144389800d187e0d840488527087a140c4c4843b068223c42638c3111ea))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x18041e68c311136225c44c87cf0c1e22d449a8463188e30ec23989af13963a44058883b016602fe61c899f1d0a21da059c207186207ec61e81c91bf61d8c3a840b190a21cb43c640a5801a30fc3898c490bee02f46188849109608343968741101e205461c8c3b02d2027447a80a1930a16e45d9409d987630fc30788b5126a02663c58c471bc601de2398e6480cb314c628889b001206e202ac00d187e1c4c62485f7017a30c40748c2b005e215c3e88813109621442ef81d10e822ecc4c4886311ea0e0c307893713da231a027c011185600bc000800b189a00f400a801718a2003461f87a30e26312461680031846309c3e988570f9e2b0402784ef09f213d40fd8207040230f461880891b82275c4c080990af616ac1e783d707c2239c46b88a7056a0adc62580ab06720a7c08e80650632021c61d8c5304f20a140b1838d0726154c62282b11d1621dc61c841d008605a40a3404f95820044615802f0002002c626803d002a005c628800d187e1e8c3898c491136225c3e988570f9e013c04485ab079e0f5c1f080550ba217642ef85e70cfa19d440b88b111ce235c4538c4b09a201ec2fe824f023602bc05e8c5300e628c44e389c913d63a4420d858f0b2e205429a885111fa1f9c3f6872d0e82252461c899f0f222ecc4d4816f10ee0454020812d028d01ce6298c4911ae312c4738c43001a30fc3e987d11302260c5048383056e311c090833f1102045420d8789102a163a02acac118561c4c000800d187e312442b87cf03c221244258c5309a6203c40a88111162235c26888a71896196c12785fd0fce1cb402a8a310ee227ac035c41b0b1d01560068c3f1302282408a878a809f2b040088c2b0002002c626803d002a005c628800d187e1e8c3898c4910ae1f3c0f9826b03fa30f46188dc113ae260446b8a310c16312c4f58c5306c2093c2d5803b8b1e106c4e487710bc61a3c5d940118002002c626803d002a005c628800d187e1e8c62488570f9e05ec01283bd0af616ac29383e70022313c43088d90bfe312c45383ed00762ac462984bb0a0e04dc21a8c31014201aa01dcc4f0002005c0068c3f0f46013c100803a809f3124627885700021f3c43085ff114e0fb41cb88d918961a04389800d187e138c424884b18a61f9c40a88f11b2a141c20d89890ee100ee6248c4f10ae00043e788610bfe229c1f6839711b2312c3408017001a30fc3d1871303fe09b461885b50c92180c01d84bb0a0e26246f986b70ee61d0c42a403b986231443898001001a30fc6148c2518a6204c42a862b1cf61d0c61c8bb30d821dfc0158c450c3e266c4d98561147e2a7a015c38d1c9d00460058c4d0002005400b803d004a0ef42bd868118a2003461f87a30e26312442b87cf158223ac0f588ad115630f44ec8011143607d40fc84e3109238f414283b8802307ac61e885700021f3c62488eb11562b04340800d187e00543d187130022314c0158c31003a26042da8ded03e60762015c68118a2003461f80150f462b040f58c3d093e312442b80010f9e23ac45585f1115a27640cf800b189a005c01e8025077a0f842bd817b0e2600cc0f88e3f109238f401d880f07720ac461d8e9108b20e340b5855f04f600ac4c189c6803b3124475800d187e30c44c08dab0b6a13146f640119582003461f87a30e2631244f281e111ba07c424a400b98a2003461f80150f461c4c0008c49113600246148c250fa6215c56286850016313c43088df11c6234c6218c2b189607ec1008c3d0f82212471e8813101e205440888f100a9002e3428ac5001e0054000800d187e312442b87cf11c222ac4b580110be2067c0058c0709c6007462940118f9e312442b8dc1187a1a14562800d187e1e8c3898c2b09a607cc424400b8f9e3124000885711c2370461e8685158a003c4b588ab002a003461f85f1033e002c00e8ba1002100763428c51001a30fc00a87a3158a1f3c624800110ae23846e08c3d093e003c4b58975076e12f466580170e261f0406b803b101e0072008c011098500ee4248e3d1001005e00b8c4d09ba30ac05a837906e612f462740179892003c562868511ca25ac43084bd09ba0dcc61540158e2600040068c3f1892215c3e78017189a00f400a8abb00e630ac0178093189e0df4027803b0f2a1e7461e8c3100c610ec21e83bd01460fb4453807b0bfa029c32d837e809f024c6278c2b005e0004626803d1892215c3e78c4301d2224403188d51896093c4bb83cf0a4e0f3421e80a7131201ec02788a718a6277425d850280c730ac0008c4910ae1f3c6e08063187900ee00a80731856005c0498c4f06fa00bc55d8001189a00f4389800d187e312442b87cf0076276c3f588a70bf2029c05c83cf077a093c6258c1d013a01dc21d80a51026203c6298c3b008e0e9404a8a6d049a26544c985d100a230e4622884902e2370a052c24f1896307455d8713014a215462985d10bce1b7203bc017189a00540398c2b0126313c1be8001007a00bc01d8c4910ae1f3c4ed88a70bf2029c1e783bd049e312c60e8dc111aa068428682c301721fac55d8713001a30fc3e987d109fa0adc2ac8a6d132a264c61c8c45008201dc409880f18a630ec1d28169188e01b442e8051110501de42a85e700ed027600b8c4d002a01cc6158093189e0df4000803d005e00ec62488570f9e) ((.seq (ReplayFast.packedGroup 6 0x23c61e406b98561a04389800d187e1e8c55d80551892225c2d887eb0fe230f434381f9186216d436087731cde36aa02ac0550d0230ac0fd8201187a1fac4284055909621540fa847680a301140058abb001a30fc00a87a30e26000462488570f9e275401b802109f622b44538c4d1856235c5138011007a08046258df710a2093c2f38813102a0ef44d08c530b56013e20d8d94808b002c55d800d187e00543d187130002312442b87cf189e275401b8021115a229c6268c2b11da239c46b807b007a00bc6218c4b049e0ef42d583cf07c202bc0488011008a204c4078815187601240fe816b1bee09ec2e88073002d012661d8c4f006e313462488570f9e00044ea88ad11da00f446b8c4b049e0ef41e685ab004230ac0178c311302005c04a80ba808b31240058001189e008442b87cf13aa229c0088037189a22b4476803d11ae312c12783bd0b5630ac55d800d187e00543d1871310aa21442f3826b002e07f424a4017989e00dc6268c4910ae1f3c00089d5115a235c625824f001a30fc518860b13d6314c03589a0802330ac3f587f30bf9002e0068c3f002a1e8c389800118921f4c42b87cf18a2005c0058c4d007a0044615802f009e313c0fd8207187a30c407480551562314c023857b0a4e0f8c1e683e100a2229c1f68099009217442ec85df0bce21040448c39013e1ae434f8c3b008a2ef204fc0e9000221840068c3f136e02ac0504089840e30c40fd8c3d0402003461f87a30e26226c6128c2f03920d940448752809300040068c3f002a1e8c0058c4d002230ac0278c4f040e07ec61e805518a2005c01e8ab118a6011c2bd88570f9e312402888a707da02641f383e1079a0f8c29385ab186203a41008861005e1c4c3e98853100e203c40a80651876029461c8169015602540588045188a21dc74c8043047e01b404f88fc808b05a46288c2d0006308c61387d3071a01d422e80411d0a370c11a85630092011415c852f0a62033416a8013059e0a4417640b198a6313c6268c2d0006312c47a824f097636540b1850708d211bc2968435055e0fcc1a6840b03bd02ae0b48c4f007a314461680031846309c4c48863137a0ad4283861f051e12e41c6807508ba370c11a81c10ac5029661d8207186207ec61e800d187e226c6128c2f0392034c3a985d70ec61b344de86be8133314438987d30f9e1f9c3f68743187201d4622861f111a21dc4de85d7176501d61c681c680a300040058c51002a005c626803d00aa2ac4629804707c20f341e780111856013c6278207186207ec61e8861005e003461f87a30e2631243e987cf0c0202ac02885d10bb2177c2f38845108219d403a88d50c1e026461c80b10d722ecc34f873118761e3445a80a5049902c60748c2b005e313401e800d187e26244db89bd02660ad415b861f0522008c0c980dd1b8605a4050c167187502661038c3103f630f4100800d187e1e8c389889b184a30bc0e483650ea202265d9869f0e3626f43668c3a80eb314c627800d187e22640048c4b11ea134425d80a113f61cc43c64051989200540088c2b009e313c0fd8c3d005e000400b800b18a2313401e80551562314c02383cf015617dc30083cd0402081c430800d187e1e8c3e988570f9e02243078051100e203c41e823f00ca30ec47e8935188e013404c8c3902d23a140368c45008601d204cc00d187e203c61d8207186207ec61e8201005e1e8c38982b1039202cc74287510bae33e40f24051956230c4389800d187e30a461287d310ae214c3eb87e70e5a1d040328c390f1a1e4445a869f11fa30ec73d8169018e19e42e780511766370c4de861e811300540088c2b009e313c0fd8c3d189217dc000800b18a2005c626803d00aa2ac46298047079a16ac1038c3104022184017800d187e1e8c389889b112e1f4c42b87d10f9e312c47a824f097622444c280a103b607243a08c3b1872214c0b18169102a204411f85351b2a23f420d8473129227344408e91133e01442e58dc310ed01560088c2b002a013c6278207186207ec61e820100022184017800b189a00f400b8c51001a30fc3d187131892226c44b88990fa6215c3e780890af616ac1e683d900aa229c1f680b118a602642ec85df0bce19f405e800500ca23f406488b5126a22dc2318c47187611cc4d789cb1d22033c41d80bf01a7081c61881fb187a0724068cdfb0ec61d4a067c32910a103266158c4f040e30c40fd8c3d040200044308c4d18a2226c44b87d30f9e312c47a89850142271c14282790392267c1c688768133314c61888610e26003461f87d310ae21244258e3d041a1fa43978743101e205411f8065187230ec47e8169014223d445a8935116e0262050c0a1186102c66188713001a30fc3e987cf1026212c42885d90bbe179c0e887e70e8630e4360869f187602967428bbc80ab002c6288001002a005c0068c3f0f460044615804f189e0804626803d01120f841ec83cf0b56081c61881fb187a218401787131892226400487d310ae17dc05580bd000a194402a8c5300ca23f405285e70192312c47a84d1097626144fd89c90162106c40a8d948193003461f80150f46000400b800b0022013c4308c2b189e081c10081fb187a3144626803d01120f64624802f079e02ac1f0805518a6215c38985f7017a1f4c002806511fa02942f385df0bb2) (ReplayFast.packedGroup 6 0x378c34f8b05162e2bbc5d98af1160630ec2eb80c102da08a457e8c390d9a3a444da8999169e2d545968acf00ee2cba01fcc2b005e0004626803d0016310407b8c4910ae1f3c6e088ab097a30f403d837303e6029c1e780468077000455f8c4d007a002c62080f71552314c0a6899109ba056c1ef8046803b313c628800b18820004624801f003a30ac01388e1189a00f43128203189e0074615800b1882000400f8c4918a2009c4708c4d007a18940fe8c3113021c4446b8c4b005e215c3e788b1114e01ec476824f077a0f3c057809103e630f42d5800d187e28c430589eb18a60b1401d4027985600bc0058c410002003461f8c4910ae1f3c6e088ab097a205c61e807b0cb219540f98051007a0dcc610824f1896279c60e81dc803b00040058c41003e313c628800d187e312444b85b110ae1f3c0bd87ab11d607ac0cf8183115a22ac05b8ccb187a0d8c12789d90bea088c0088c310e2226042da8a2b176627943438c53056205d4142838d17dd00466208c3d044607c4138828b07be06741e380f9071a0152005c001001a30fc62488971132215c3e78713001601bc00e8abb004e313c01f8c2b01e603d462681bb001e237c621804f0f3a1e4c618884d087600444c788a714c6271a027c00100160074013803f185603d40dd8c49189a234c62588df188601bc55d800f12de03cc6278713001a30fc6fb884b0fe62f9c409880f102a23c402f403f8002002c00e8027189e01bc0068c3f0f3e011407b8df7007e03d4035403f807e003461f8713001601bc00e8abb0f3e011407b884b1bee1fcc11f8811102a138c629802509ba00040138c4f18921f4c42b87cf009e23642ff8c4b114e12ec4ee8a6314a2140c47e85ad1292163c42e841b1395013e0068c3f0e26002c037801d15761e7c02280f7109637dc3f9823f0196203c61d87eb187a20542718c530fea009426e80f101d600040138c4f1892308c61388570f9e22b445585db02fe020c5328a510bea16b428b85190b26068c24582131d1a030c2a28542807f003461f8713001601bc00e8abb0f3e011407b884b101e30ec6fb87f3047e20542718c5302f600040138c4f1892003c4718975123605fc01f8c4a808b312462688e3022d009e55d806f0e26003461f8c4910ae1f3c3d089d5004200544248011114d0076005806900de1c4c000800d187e312442b87cf003a009c5608ac5156221846268c5306ee03d4615879f11b217fc0128c4b114e12ec1f68045101e20544088c3b009e140c2838989026e30c42da86b90ee61922027cc53189612ec6268c510b5a149c6ca8593078a040c2a9838d1292013c02ac2b118710116004802715622264560800110c231240058ac5189a03d461588d9003a314c62584bb13f6215c3e785ff114e0fb41cb8025001a30fc3cf817b01ee0ddc0378713185230943e988530e5e1d0c3eb87e70fda1e340328c390ff6180c3138e7b11fa252402285030a0e262409b8bb2808b21746258c510fa61f443e7857d0a4a01d40e98c450c3e21dc4da85cb1101009e005806f0e2600040068c3f003e01143d0879f0f2a1e4c615802710990116000800b003e00740378713001a30fc6248c29184a212c71e88491026203c40a88111876011461584d301ea31340288971001e237c0138c4b12de310c73d88f1007d01160068c3f0e26002c0378001003e212c4078c3b102638f40328811102a212400e8c49185230943e988570f9e0114430837711c623642ff8c4d1896229c01288f1072e0fb43a187e70fda39ec61c88fd1292013c2818507131204dc3c28bb2809f21746298c510fa61f443e7857d0b5a365403a841b08e6311444085cb10ed01160bd800d187e1c4c005806f0002007c425880f1876204c6298e3d00ca2054424801d18a201a462487d310ae1f3c02888eb03d6067c45688ab02fe30f44ec8a1b0be2127c11f880111fa0ac401f838d036215ec2d583b9058e365200fcc4901e603dc00a8c2b189a238c430401d98a2002c034806100ba01bc3898001001a30fc62485b10fa6215c3e78c4f0f422b0400a884b03c238f4424880f102a314c0328c3b00a203d407580f118560074027817b11d607ac0cf84dd004a22b44558c3d13b217d42f8849f021e08fc40088fd056201141c681b10af60f941e483e10772157c7568291003d01466248c4d001e23844b5404f801a30fc389800b00de313c56087a100020054425880f1876078471e806518a620544248c5100d2018462487d310ae1f3c615801d02f623ac0f5819f115a22ac05b8c3d06c6093c4ec85f50be203ac078849f047e200447e82b1071a01140d8857b07ca0f6c1f083b90abe067407e8eac808b314c627806900b201840068c3f189200fc48e89eb188e2374239829912fe260c18d82b6802b312407980f7185623ac05b400b8e2600040068c3f189230a461288570f9e00543d1800b157601140288055100e204c407881518a630ec03980b503f6081c1008c3d186211446e089db0fd631344538849007a17cc03d85d10bbe179c73980b3187205a404a8089189623d470489850b56013c4d040898002313401e802f1876314c00687d310ae02241de85ab079e0f64057809d020623f451d8590812b1d8c39886c0811324e436e40739576003461f87a30e26312442b87cf18561a04035884903ea))))) ((.seq (ReplayFast.packedGroup 6 0x229c61d807b02da014c0534023989200740008c510016310400f800718560804008886106ee00bc0068c3f10ae1f3c0138051014e02a403d88a707da016401e804b1896234c307808d1312006461887110046314c02383df0af60f5c0bc804304c5008e6248c510002002c620801f000e007461582010022012c6258059007a00bc4308377001a30fc02880a90c1e029c469808d003230c4388898911aa310c42b87cf00f6229c1f680270fa20fa44f688c7183a24f41de83df0af60f341eb88cf008630e45d986bf0562178c34f838d138e30ec1d3816d009a0b6c03680230215012e0008059007a312400e88570f9e001c615800b1882080400f8c51002221841bb802f00a2029c03d88a707da02a4013800d187e093c048808b00960ef404683df0af6149c1f183e11312233c2818c390682130425d84c7096a1c3447a8c530436224421d8173139203a413989a5022a20cc3c4404b803a002c620800718560804000801f18923144008886106ee00bc02880a9010e024402c824f10ae1f3c053807b114e0fb40068c2d0006308c44c8c270012003c46f88d312ba310c0258989087610d42178c310e22272402e8c530976106c2e989fb0a0605dc2d6822b01d90176127803d009e26944d189a7053230ec0b6804d060a0c441f283f100d90166624801d000231440058c41003e001c6158201002221841bb802f189a237c4698c4318960164191831f0562013c61c8c53119e12ec2e94059800231440058c41003e001c00e8c2b040200444308c49189a234c62588df1886003c0138377005e003461f805918a612ec2e988cf02f230e461d870d024201544c4843b138e30c44cc869f1d41016600e800b1882001c61582010002007c6248c51002221841bb802f00a202a462688d31896022c04888df1886029c03d8027009e0a6402a898908763134007885700021f3c62488a70016310461887111392271c4d28e91187605b402c896f0bbe2ecc34786930e8e30e408588cf045217ea02cc04f134a30ec02689a71346003461f893115262a24182878d06221cd4085806c80ab30ac017800108920e0a028c027189200740008c510016310400f800718560804008886106ee00bc14082c306260f3c28688cf18720ac4028803d071a39441e388d3049e312a028c001056231241bb8c4d11be234c6218c4b0646014421d8d0f0706013c629405180020ac462183230e1a002c620800d187e30c4347805118a6343c0bc898904c501466218c4d001e013c14c8383131227245d989a51346269c2ef8c3b12de01344988304809f1f4c3e88c471252070a013cc49003a0004628800b1882007c0038c2b040200444308377005e003461f88570f9e30f41cb807d0072088c45388d300f617f462580a70bda12ec263828109a2314c138827702e605b44198149186100460008c49004e2384626803d0c49001e000800b1882007c00e8c51001a30fc62488570f9e0044430837711c623642ff8c4d1896229c01e839707da0d843cc83df0af6149c1eb803f03fe07d461887110b6a010c5d989890a0e12ec629804f0402001a021cc510fa61f3c3478693187208a40b8802b188a187c44688771336010c0a3404f98623104419882b187605b413a8229045a30e434780d0800f007462480010022218446c8c4b06ee002c620801f18a2238c626803d06c2149c42b87cf0bfe229c1f689890a0e12d4263803f03fe30c42da871103ea0f9c1f083d9001a30fc1cb8799004a23a40bd8c2d0006308c6138c29184a013c02886b11bc61a7c3a98c3b0e361da40b686490cf619cc0e88653009a0a641c18cfd019600b4009833101360cac1a5809701be057c4d38a9f000e2a62028c78f0e661b02027c01d18920004008886111b2312c1bb800b1882007c62888e3189a00f41b0852710ae1f3c2ff88a707da262428384b5098e130401f81ff186216d4388857b07be003461f83970f321f4c11687430e5e1b043c6869f0c0630ec0b682750476013c61c802b188a187c4468877133626cc2df8561153e2904401404f98a230b40018c29184a0ac43fb87df071a194c2af855b019628fc22c84550a8100fe6248c510002218446c8c4b11c600741bb8c4d007a0d841ef800d187e215c3e785ff114e0e5c3cc817b0016310430988cf131210ec61c8c310e1a1a3c2da8bb2802300040058c41003e0074628800d187e312442b87cf0f5623ac0f5819f030622b445580b7187a03ec12789d9143617d401e81f5044600441388c3105161c442da819d020a2eca00ecc5100163104000800d187e312442b87cf189e00744c8814d157e2aa46268c5301ee00f401d8c2b005e00fc47688d71162281431280471896229c0f981fd07be0f3c03d8c3d186202bc3888091009e014402a87630d3e3a7c61d868f018208a461c40558f161cc435f4051988230fc116872d01820ed43c5404f801a215c00087cf1892313c628801d157e2aa4629803b007e22c445389910016310446b8c4b185600bc62680f700f623b401e8047079e02bc048862503fa05340f98c3d18621c441628b1915ce2b841278b4315ea2c241ec83df140a2d7c5ad8b3911ce2c9c59d8aeb0d4e2dbc5a48b13169a2d845b58b1f16822d5c5b88c3f161a2cd43e98b2916661f445918b2111363094617878d0f121c6c38e872d0e62) ((.seq (ReplayFast.packedGroup 6 0x5e46878c3b131210ec090868d141630c414c83af0b1e1e5c1a280910589007e0088c4f0016310400a8c2b040203cc07d802f1892215c00087cf000e007400b88df18860c8c00d8c3d13b6229c03d80a70172003c0278055131210ec61887111baa0b74743401d988a264c30f401b9892004462780fb002e237c0038ab9001e002c620801518560804079802f0002006c62984bb0ba610ac0bc8c3918761c344ca8121138e262402a401b9892004462780fb002e237c621800f0016310400a8c2b040203cc0178007009e01544c4843b18621c446ea8e87132a264c4d28c39188a30ec0b880410856013413f806c802f001c55c800f0022313c0058c41002a30ac10080f3005e000462488570f9e370445585db00c630f403d8711014e0a04286842b09fa30e44c48abc802b0044627800700163104000800d187e312442b87d102f6011407b803d06e2009400a83bd0a4e006c61e81f5002e312c46c86070bb6050200dc0070002312442b87cf011d005e0038045004a05ec0088c4f06e2000401e800b188203dc00a83bd07ca149c1ef800d187e312442b87cf002e17fc30988a7131210ec4ed89dd00fe30c461e85030e2216d421584bb1be630e4629869f132a18540388c3b055a375200bc007008a00940bd8011189e0dc4000803d0016310407b8015077a0f9429383df001a30fc62488570f9e37042ed8c3d09fa140c215898902fe30e4629870d03c6185200ac007008a00940bd8011189e0dc4000803d0016310407b800d187e31246148c2510ae1f3c0078ab911c61a0c6e088ab0bb625d461e85f103ea0054625806712362494629865302fe140c28e85ad0a4e10ac1e38c390e1a0ac44ca87e5071a272c537841b147a165a00ac00b1882004462787cf1892000442b88e31b8230f40fa80071572003c34189750bb60114012817b06e200f407b800d187e30b40018c23184e005401a8057006200cc014802d1862004c3d28335010a36ac16987fb002e314c0bf85030a3a14940bc81d305e1005e6188711001e225c2d8804f12520a6400b89891baa2ecc4ca8686802f313c1b8800318461f4c27e851f0a46149c15e8309060a0f1c1c082d708960b4200ac00b1882004462787cf1892000442b88e31b8230f40fa80071572003c34189750bb60114012817b06e200f407b800d187e0054629817f0a06147428f85230a4e10ac0bc83c7187230ec38689950242271c4e5829910fa262410c82be802b312442b80010f9e238c45585f11b8230f40038ab9001e1a0c4ba80110bb601140bd8c4f0016225c2d88c29184a036c027892f0ca628e400a8989087630c438885b51baa2654343807f176500566208c4f03ea2ae41b8803d01ee13f428e851f08560e0c61c8c17132a38a2008c00700163104000800d187e312442b87cf13aa00dc55a8021115a229c62680151856024c47688d700f600f40178203040207cc0fe8c4b187a30c4127871113020ef430585ab079e314c0578091058a012400b869f0bc637b2003c00b188200040068c3f1892215c3e887cf003a001c0088c2b005e03cc100801b10c20ddc00f8c4d158e01f401e89b10046312c0cb89ed004e262400c8c310e22082c05380a900f6183c45388c7183a24dc53f83bd07be1e0c3cb8c3f185230943c6871b0e5e1ccc3298bb3018a16ec2ef8668804f000400f8c4d007a312400e8007003621841bb800b18820044615820101e600bc628843d0892394402382b102e230e2011c0070002007400d800b003e2b1c4d88c4d007a3124430837718820044615820101e600bc62888570f9e0d841ef857b079e149c1f1843d119e029c0548989187201ec045870d0562229c311838d07da140c1a088f51122375474883a70ab6042c11581b4803f312400e8001000e006c4308377001631040088c2b040203cc0178c51001a30fc55788df11a6314c6218c4b0976174c01c88cf02f230e461d870d056204841918055131210ec61887970d1e072a00dcc4910ae1f3c50b8a2311590046003801d18a2002c6208001001a30fc6248c2d0006308c61388570f9e05ec01d886106ee238c46c88e90bfe31345638c4b114e03dc01e802513620d841cb83ed007e15ec29383e507ae0f843cc81ff18621c442da804317661b044c489c5137a1a7c283861f1876130425a802b00220a641c1804d19fa0af4016828f00260fd41f9846b059a0c32008cc39185230943e987d1188e075c44089451276172c3718e9b0fee194a003c01d18a2002c6208001001a30fc624801f000e30ac0178201002221841bb8023004e313403e803d0f2e30c40b9801b1896006421e8449008f0364247401b80163104011800d187e000400f801d000e30ac1008c510022009c03e8797186205cc626803d189221841bb802f06c20f7c1e783e3087a0fec4678271014e02a44c48019087630e4115807b011623d434882b10216020444889c7071a006c748899905c9009e0118c49003a0004628800b1882007c0038c2b040200444308377005e003461f88df11a6310c625802718a612ec2e98039119e05e43cb8c39187630c4158812108760c8c02a4027800231440058c41003e001c00e8c2b040200444308c4911a6312c46f8c43001e008c1bb802f001a30fc42b87cf009e0c7c02a8989087630c43888797139230f41cb89a50446) (ReplayFast.packedGroup 6 0x1892215c3e78001001631040038011189e0054615802f01e6080400b8c4d007a0dd4009800313b6229c03d80a7079e25dc0028c5302f20092002c017189a003c6258011189e00546158001007a002c620820101e60dd40178c4910ae1f3c003800313b6229c03d80a7079e25dc60e85f7001a30fc6148c250fa62a940cb867f13da0be4329882514722a72001c013001e312c624801b11aa310c5938015185600446278017189a0dd459d8001007a2d2459b800b1882080458880f3005e2bac5b18007163e2d045ab8b71001a30fc5868b350fa62ca442b8b330fa22c8c3e78b21161630f40108b6f18a6007c5a6802700322bd46188711085605e457e8c39160230ec4ca800302421a7c5a883a515e62d0c1de83cf0a4e0f9405380a900f601e43078ae3114e2b9c4ee8a591496296c5ac8503162e2d9c5b489f300b62d7c4638185031e2c14576801d1342106c4d48b531662001412586f116322bec56b4005801a30fc0048c29185e04ec3c380050e45007661e8011189e002c6208015185608040798017189a0dd40178001007a0084629801302f230ec09083a5077a0f3c0538079001e312c624801b11aa310c00f83e5000e02a4013801918621c4429388570f9e01ec45389dd0a06016c0c78aed030a2c140068c3f13e62d7c2158c390006296c5b48a4b16ce296458b8b590c1e2b9c5718b430d3e2bcc4ca8b5116022bf457a8b4d16de2c2c5938b3b16922cdc5888aeb16c62c7c5a08b5716e22c3459a87d316522ccc3e88b2316421774446885d13761b945968b3116aa1b1c57c8ad2802700546158011189e005c6268375000200f40078c4b0016310410080f3005e003461f85d313e6008a001c007132a1c340078c4b1892006c46a8c430022313c0108c53004e10bc21a801f002a30ac00b8c4d06ea000401e801d0016310410080f3005e003461680031846309c4e389cf10ba106c62383a5077a16ac1e783e5014e02a475180790326004c06e80df07ea0c1c2c782cd1b75009e00d8015185600446278017189a0dd4000803d0016310410080f3005e10f4224804712ee05b4012c3a505e1007e00a8c2b0022313c00b8c4d06ea000401e800f1896002c620820101e61f4c3e88989087a007c4bb89b7183a1992010c001002e313401e800f18960044627800b18820054615820101e600bc003800d187e2a944f6801f1312008c2158c3900e200841384023985631341ba8c4b10ae1f4414083df015225dc3078c1d118d00866248011001e312c0038aa5003e00646188711131226546ea85dd0bce1f4c33f800d187e065c00d8015001631040008c29184a088c1128221082e29bc4518a390cd2194a00fc01b002a30ac0088c4f002e31341ba8001007a001c00e800b18820804079802f189210f4224804712ee39440b880a318720fb44ca8416803700546158011189e005c6268375000200f40078c4b0016310410080f3005e003461f8c4910ae1f3c45585db00f6029c1e7850d12ee140c60e89f303b9005e0078c4b002a30ac0088c4f0002312446981bb06ea005a007c011189e002c620801518560804079802f000e000462488570f9e03ec0078c4d007a093c1de83df079e149c21e80a70152262403d88ab114e276c4ee8c3d0a0610ac25d83411872314c47a870d132a02b2007c011189e03ec0008007003a002c620801518560804079802f001a30fc62488570f9e003c55c801711be234c6218323003630f44ed88a700f6029c140859906aa143400f8c530976))))))))))))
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
def cut : Nat := 0x2000000000008000000000000000100010000001000000000000000000000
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
((.low 2 [4, 6, 10, 18, 34, 66]), 0x2082102202402803004005),
((.up 3 [1, 11, 19]), 0x4e05c03803),
((.up 3 [1, 11, 35]), 0x8e05c03803),
((.up 3 [1, 19, 35]), 0x8e09c03803),
((.low 3 [4, 7, 11, 19, 35, 67]), 0x20c2182302602c03804007),
((.up 4 [3, 8, 36]), 0x9204404807),
((.up 4 [2, 8, 20]), 0x5204404805),
((.up 4 [2, 8, 36]), 0x9204404805),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.up 4 [8, 20, 36]), 0x920a408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 6 [8, 2, 14]), 0x3a04406805),
((.up 6 [8, 2, 22]), 0x5a04406805),
((.up 6 [8, 2, 38]), 0x9a04406805),
((.up 6 [8, 14, 22]), 0x5a0740880d),
((.up 6 [8, 14, 38]), 0x9a0740880d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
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
((.up 8 [7, 24, 72]), 0x1220c40880f),
((.up 8 [6, 16, 72]), 0x1220840880d),
((.up 8 [6, 24, 72]), 0x1220c40880d),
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
((.up 10 [12, 14, 2]), 0x3a0640a805),
((.up 10 [12, 14, 26]), 0x6a0740c815),
((.up 10 [12, 2, 26]), 0x6a0640a805),
((.up 10 [12, 26, 74]), 0x12a0d40c815),
((.low 10 [9, 14, 2, 26, 42, 74]), 0x4504a03403805409004),
((.cycle [10, 12, 26, 28]), 0x720d40c815)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.endpt 9 0), 0x8a903),
((.up 11 [12, 15, 3]), 0x3e0640b807),
((.up 11 [12, 15, 27]), 0x6e07c0c817),
((.up 11 [12, 15, 43]), 0xae07c0c817),
((.up 11 [12, 3, 27]), 0x6e0640b807),
((.up 11 [12, 3, 43]), 0xae0640b807),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [12, 27, 75]), 0x12e0dc0c817),
((.up 11 [12, 43, 75]), 0x12e15c0c817),
((.up 11 [27, 43, 75]), 0x12e15c1b817),
((.low 11 [9, 15, 3, 27, 43, 75]), 0x22c2582b03603c05c09006),
((.low 11 [12, 9, 15, 3, 27, 75]), 0x22c2581b01e03005c09006),
((.cycle [11, 12, 27, 28]), 0x720dc0c817),
((.endpt 10 0), 0x8b903),
((.up 12 [11, 10, 28]), 0x720640b815),
((.up 12 [11, 10, 76]), 0x1320640b815),
((.up 12 [11, 28, 76]), 0x1320e40c817),
((.up 12 [10, 16, 76]), 0x1320840c815),
((.up 12 [16, 28, 76]), 0x1320e410819),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x2302602c0380400640a008),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x2302602c0380400640b008),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x2302602c0380320580a008),
((.low 12 [11, 10, 16, 28, 44, 76]), 0x2302602c0380400640b014),
((.low 12 [11, 10, 16, 4, 44, 76]), 0x2302602c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 76]), 0x2302601c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x2301601c0200320580a008),
((.cycle [12, 28, 44, 60]), 0xf21641c819),
((.endpt 11 2), 0x8c907),
((.endpt 11 7), 0x8c911),
((.up 13 [14, 15, 77]), 0x13607c0e81b),
((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [14, 45, 77]), 0x13616c0e81b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 13 [29, 45, 77]), 0x13616c1d81b),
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
((.up 15 [13, 31, 47]), 0xbe0fc0f81b),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.up 16 [15, 12, 8]), 0x4207c0c811),
((.up 16 [15, 8, 32]), 0x820840f811),
((.up 16 [15, 8, 48]), 0xc20840f811),
((.up 16 [14, 12, 8]), 0x420740c811),
((.up 16 [14, 8, 32]), 0x820840e811),
((.up 16 [14, 8, 48]), 0xc20840e811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [12, 8, 48]), 0xc20840c811),
((.up 16 [8, 32, 48]), 0xc210410811),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 82]), 0x14a0b414825),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [22, 26, 50]), 0xca0d416825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.low 18 [17, 22, 26, 2, 50, 82]), 0x2482903203405809411004),
((.low 18 [17, 20, 26, 2, 50, 82]), 0x2482903203405009411004),
((.low 18 [17, 20, 22, 2, 50, 82]), 0x2482903202c05009411004),
((.low 18 [17, 20, 22, 26, 2, 50]), 0x2481901a02c05009411004),
((.cycle [18, 20, 26, 28]), 0x720d414825),
((.endpt 17 0), 0x92903),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 51]), 0xce0dc14827),
((.up 19 [20, 27, 83]), 0x14e0dc14827),
((.up 19 [20, 3, 51]), 0xce0a413807),
((.up 19 [20, 51, 83]), 0x14e19c14827),
((.up 19 [23, 27, 3]), 0x6e0bc13807),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.low 19 [17, 23, 27, 3, 51, 83]), 0x24c2983303605c09c11006),
((.endpt 18 0), 0x93903),
((.up 20 [19, 18, 24]), 0x620a413825),
((.up 20 [18, 24, 84]), 0x1520c414825),
((.up 20 [18, 28, 84]), 0x1520e414825),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x2502a01c03005209812008),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x2501a01c03005209812008),
((.cycle [20, 28, 52, 60]), 0xf21a41c829),
((.endpt 19 11), 0x94919),
((.up 21 [22, 23, 29]), 0x760bc1682b),
((.up 21 [22, 23, 85]), 0x1560bc1682b),
((.up 21 [22, 29, 85]), 0x1560ec1682b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 21 [22, 53, 85]), 0x1561ac1682b),
((.up 21 [23, 53, 85]), 0x1561ac1782b),
((.up 22 [21, 30, 54]), 0xda0f41682b),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 18, 30, 6, 54, 86]), 0x2582b03603c05a0a81200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.low 22 [21, 24, 18, 30, 54, 86]), 0x2582b03603c0600b415024),
((.cycle [22, 30, 54, 62]), 0xfa1b41e82d),
((.endpt 21 11), 0x96919),
((.endpt 21 19), 0x96929),
((.up 23 [24, 19, 31]), 0x7e0c417827),
((.up 23 [21, 31, 7]), 0x7e0bc1580f),
((.up 23 [19, 31, 7]), 0x7e0bc1380f),
((.up 23 [19, 31, 55]), 0xde0fc17827),
((.low 23 [21, 19, 31, 7, 55, 87]), 0x25c2b83703e05e0a81300e),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.cycle [23, 31, 55, 63]), 0xfe1bc1f82f),
((.endpt 22 11), 0x97919),
((.endpt 22 19), 0x97929),
((.up 24 [23, 22, 8]), 0x620bc16811),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [23, 32, 8]), 0x820c417811),
((.up 24 [22, 20, 8]), 0x620b414811),
((.up 24 [22, 32, 8]), 0x820c416811),
((.up 24 [20, 32, 8]), 0x820c414811),
((.up 25 [26, 27, 29]), 0x760dc1a833),
((.up 25 [26, 27, 57]), 0xe60dc1a833),
((.low 25 [27, 29, 17, 9, 57, 89]), 0x2642c83903a06c0cc11012),
((.low 25 [26, 29, 17, 9, 57, 89]), 0x2642c83903a0680cc11012),
((.low 25 [26, 27, 29, 17, 9, 57]), 0x2641c81d0360680cc11012),
((.cycle [25, 26, 27, 28]), 0x720dc1a833)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.endpt 24 12), 0x9991b),
((.up 26 [25, 30, 18]), 0x7a0d419825),
((.up 26 [25, 30, 10]), 0x7a0d419815),
((.up 26 [25, 30, 58]), 0xea0f41a833),
((.up 26 [25, 18, 10]), 0x6a0cc12815),
((.up 26 [25, 18, 58]), 0xea0d419825),
((.up 26 [25, 10, 58]), 0xea0d419815),
((.up 26 [30, 18, 10]), 0x7a0d412815),
((.up 26 [30, 18, 58]), 0xea0f41a825),
((.up 26 [30, 10, 58]), 0xea0f41a815),
((.up 26 [30, 10, 90]), 0x16a0f41a815),
((.up 26 [18, 10, 58]), 0xea0d412815),
((.up 26 [18, 10, 90]), 0x16a0d412815),
((.up 26 [10, 58, 90]), 0x16a1d41a815),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 30, 18, 10, 58, 90]), 0x2682d03a03c06a0c812014),
((.low 26 [25, 28, 18, 10, 58, 90]), 0x2682d03a03806a0c812014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.low 26 [25, 28, 30, 18, 58, 90]), 0x2682d03a03c0700d419024),
((.cycle [26, 28, 58, 60]), 0xf21d41c835),
((.cycle [26, 30, 58, 62]), 0xfa1d41e835),
((.endpt 25 11), 0x9a919),
((.endpt 25 19), 0x9a929),
((.endpt 25 21), 0x9a92d),
((.up 27 [28, 31, 91]), 0x16e0fc1c837),
((.up 27 [25, 31, 19]), 0x7e0dc19827),
((.up 27 [25, 31, 11]), 0x7e0dc19817),
((.up 27 [25, 31, 91]), 0x16e0fc1b833),
((.up 27 [25, 19, 59]), 0xee0dc19827),
((.up 27 [25, 11, 91]), 0x16e0dc19817),
((.up 27 [31, 19, 11]), 0x7e0dc13817),
((.up 27 [31, 19, 59]), 0xee0fc1b827)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 27 [31, 11, 59]), 0xee0fc1b817),
((.up 27 [31, 11, 91]), 0x16e0fc1b817),
((.up 27 [31, 59, 91]), 0x16e1dc1f837),
((.up 27 [19, 11, 59]), 0xee0dc13817),
((.up 27 [19, 59, 91]), 0x16e1dc1b827),
((.up 27 [11, 59, 91]), 0x16e1dc1b817),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.low 27 [28, 25, 31, 11, 59, 91]), 0x26c2d83b03e0700dc19016),
((.low 27 [28, 25, 31, 19, 11, 91]), 0x26c2d81f03806e0c813016),
((.low 27 [28, 25, 31, 19, 11, 59]), 0x26c1d81f03806e0c813016),
((.cycle [27, 31, 59, 63]), 0xfe1dc1f837),
((.endpt 26 11), 0x9b919),
((.endpt 26 19), 0x9b929),
((.up 28 [27, 26, 32]), 0x820e41b835),
((.up 28 [27, 26, 20]), 0x720dc1a829),
((.up 28 [27, 26, 12]), 0x720dc1a819),
((.up 28 [27, 26, 60]), 0xf20e41b835),
((.up 28 [27, 32, 12]), 0x820e41b819),
((.up 28 [27, 32, 60]), 0xf21041c837),
((.up 28 [27, 20, 12]), 0x720dc14819),
((.up 28 [27, 20, 60]), 0xf20e41b829),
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
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 12, 92]), 0x1721041c819),
((.up 28 [32, 60, 92]), 0x1721e420839),
((.up 28 [20, 12, 60]), 0xf20e414819),
((.up 29 [30, 31, 13]), 0x7e0f41d81b),
((.up 29 [30, 21, 13]), 0x7a0ec1581b),
((.up 29 [30, 13, 61]), 0xf60f41d81b),
((.up 29 [31, 21, 13]), 0x7e0ec1581b),
((.up 29 [31, 13, 61]), 0xf60fc1d81b),
((.up 29 [25, 13, 61]), 0xf60ec1981b),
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
((.up 30 [26, 14, 62]), 0xfa0f41a81d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.up 30 [22, 14, 62]), 0xfa0f41681d),
((.up 30 [22, 14, 94]), 0x17a0f41681d),
((.cycle [30, 32, 94, 96]), 0x1822f42083d),
((.up 31 [32, 29, 23]), 0x820fc1d82f),
((.up 31 [32, 29, 63]), 0xfe1041f83b),
((.up 31 [32, 27, 23]), 0x820fc1b82f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 31 [32, 23, 15]), 0x820fc1781f),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [32, 15, 63]), 0xfe1041f81f),
((.up 31 [32, 63, 95]), 0x17e1fc2083f),
((.up 31 [29, 27, 23]), 0x7e0ec1b82f),
((.up 31 [29, 27, 63]), 0xfe0fc1d837),
((.up 31 [29, 23, 63]), 0xfe0fc1d82f),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f),
((.up 31 [27, 23, 95]), 0x17e0fc1b82f),
((.up 31 [27, 15, 63]), 0xfe0fc1b81f),
((.up 31 [27, 63, 95]), 0x17e1fc1f837),
((.up 31 [23, 15, 63]), 0xfe0fc1781f),
((.low 31 [29, 27, 23, 15, 63, 95]), 0x27c2f83f03f0740d81701e),
((.low 31 [32, 29, 27, 23, 15, 95]), 0x27c2f82003f0740d81701e),
((.cycle [31, 32, 95, 96]), 0x1822fc2083f),
((.endpt 30 0), 0x9f903),
((.endpt 30 12), 0x9f91b),
((.up 32 [31, 30, 28]), 0x820fc1e839),
((.up 32 [31, 30, 96]), 0x1821041f83d),
((.up 32 [31, 28, 96]), 0x1821041f839),
((.up 32 [30, 28, 96]), 0x1821041e839),
((.up 32 [28, 24, 96]), 0x1821041c831),
((.low 32 [30, 28, 24, 16, 64, 96]), 0x500600410780e018020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0x5006004107c0e018020),
((.low 32 [31, 30, 24, 16, 64, 96]), 0x5006004107c0f018020),
((.low 32 [31, 30, 28, 16, 64, 96]), 0x5006004107c0f01c020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0x5006004107c0f01c030),
((.low 32 [31, 30, 28, 24, 16, 96]), 0x2803002083e0780e018020),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x5002083e0780e018020),
((.endpt 31 7), 0xa0911)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.endpt 31 11), 0xa0919),
((.endpt 31 13), 0xa091d),
((.endpt 31 14), 0xa091f),
((.endpt 31 19), 0xa0929),
((.endpt 31 21), 0xa092d),
((.endpt 31 25), 0xa0935),
((.endpt 31 26), 0xa0937),
((.up 34 [36, 38, 50]), 0xca13424845),
((.up 34 [36, 38, 2]), 0x9a12422805),
((.low 34 [33, 38, 42, 50, 2, 98]), 0x5106206409811421004),
((.endpt 33 0), 0xa2903),
((.endpt 33 9), 0xa2915),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 51]), 0xce13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.up 35 [36, 51, 3]), 0xce12423807),
((.low 35 [33, 39, 43, 51, 3, 99]), 0x28c3183305609c11c21006),
((.endpt 34 0), 0xa3903),
((.endpt 34 10), 0xa3917),
((.up 36 [35, 34, 52]), 0xd212423845),
((.up 36 [35, 52, 4]), 0xd212423809),
((.up 36 [35, 52, 100]), 0x1921a424847),
((.up 36 [34, 44, 52]), 0xd216424845),
((.up 36 [34, 52, 100]), 0x1921a424845),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 40, 52, 4, 100]), 0x2903203405009211822008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x2903202c05009211822008),
((.low 36 [35, 34, 40, 44, 52, 100]), 0x290320340580a012423044),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x2901a02c05009211822008)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.cycle [36, 44, 52, 60]), 0xf21a42c849),
((.endpt 35 11), 0xa4919),
((.endpt 35 13), 0xa491d),
((.endpt 35 19), 0xa4929),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 45]), 0xb613c2684b),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.low 37 [39, 33, 45, 53, 5, 101]), 0x2943283505a09c12c2100a),
((.low 37 [38, 33, 45, 53, 5, 101]), 0x2943283505a09812c2100a),
((.endpt 36 0), 0xa5903),
((.endpt 36 12), 0xa591b),
((.up 38 [37, 34, 46]), 0xba13425845),
((.up 38 [37, 34, 54]), 0xda13425845),
((.up 38 [37, 34, 6]), 0x9a12c2280d),
((.up 38 [34, 46, 54]), 0xda17426845),
((.up 38 [34, 46, 6]), 0xba1342280d),
((.up 38 [34, 54, 6]), 0xda1342280d),
((.up 38 [34, 54, 102]), 0x19a1b426845),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.low 38 [37, 40, 34, 46, 54, 102]), 0x2983303605c0a013425044),
((.low 38 [37, 40, 34, 46, 54, 6]), 0x2981b02e05009a1282200c),
((.cycle [38, 46, 54, 62]), 0xfa1b42e84d),
((.endpt 37 11), 0xa6919),
((.endpt 37 19), 0xa6929),
((.endpt 37 31), 0xa6941),
((.up 39 [37, 35, 47]), 0xbe13c25847),
((.up 39 [37, 35, 55]), 0xde13c25847),
((.up 39 [37, 47, 55]), 0xde17c2784b),
((.up 39 [35, 47, 55]), 0xde17c27847),
((.up 39 [35, 47, 7]), 0xbe13c2380f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.up 39 [35, 47, 103]), 0x19e17c27847),
((.up 39 [35, 55, 103]), 0x19e1bc27847),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.low 39 [40, 37, 35, 47, 55, 103]), 0x29c3383705e0a013c25046),
((.low 39 [40, 37, 35, 47, 55, 7]), 0x29c1b82f05009e1282300e),
((.cycle [39, 47, 55, 63]), 0xfe1bc2f84f),
((.endpt 38 7), 0xa7911),
((.endpt 38 11), 0xa7919),
((.endpt 38 13), 0xa791d),
((.endpt 38 19), 0xa7929),
((.endpt 38 31), 0xa7941),
((.endpt 38 35), 0xa7949),
((.up 40 [39, 38, 8]), 0xa213c26811),
((.up 40 [39, 36, 8]), 0xa213c24811),
((.up 40 [39, 48, 8]), 0xc214427811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [38, 48, 8]), 0xc214426811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 41 [43, 45, 57]), 0xe616c2b853),
((.low 41 [42, 45, 33, 57, 9, 105]), 0x548690720b414c21012),
((.low 41 [42, 43, 33, 57, 9, 105]), 0x548690720ac14c21012),
((.low 41 [42, 43, 45, 33, 9, 105]), 0x5486905a0ac14c21012),
((.endpt 40 0), 0xa9903),
((.endpt 40 12), 0xa991b),
((.endpt 40 24), 0xa9933),
((.up 43 [44, 59, 107]), 0x1ae1dc2c857),
((.up 43 [47, 35, 11]), 0xbe15c23817),
((.up 43 [47, 35, 107]), 0x1ae17c2b847),
((.up 43 [47, 59, 11]), 0xee17c2b817),
((.up 43 [35, 59, 11]), 0xee15c23817)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 43 [59, 11, 107]), 0x1ae1dc2b817),
((.low 43 [41, 47, 35, 59, 11, 107]), 0x2ac3583b05e0ae14823016),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 35, 59, 11, 107]), 0x2ac3583b0580ae14823016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 11, 107]), 0x2ac3582f0580ae14823016),
((.low 43 [44, 41, 47, 35, 59, 107]), 0x2ac3583b05e0b015c29046),
((.low 43 [44, 41, 47, 35, 59, 11]), 0x2ac1d82f0580ae14823016),
((.cycle [43, 44, 47, 48]), 0xc217c2c857),
((.cycle [43, 47, 107, 111]), 0x1be35c2f857),
((.endpt 42 11), 0xab919),
((.endpt 42 19), 0xab929),
((.endpt 42 21), 0xab92d),
((.endpt 42 26), 0xab937),
((.endpt 42 31), 0xab941),
((.endpt 42 37), 0xab94d),
((.endpt 42 38), 0xab94f),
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
((.up 44 [48, 12, 108]), 0x1b21842c819),
((.up 44 [36, 60, 12]), 0xf216424819),
((.up 44 [60, 12, 108]), 0x1b21e42c819),
((.up 45 [46, 47, 13]), 0xbe1742d81b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.up 45 [46, 37, 13]), 0xba16c2581b),
((.up 45 [41, 37, 13]), 0xb614c2581b),
((.up 45 [41, 61, 13]), 0xf616c2981b),
((.up 45 [37, 61, 13]), 0xf616c2581b),
((.low 45 [46, 47, 41, 37, 61, 109]), 0x2b43683d05e0b816c2904a),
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
((.up 47 [39, 63, 111]), 0x1be1fc2f84f),
((.cycle [47, 48, 111, 112]), 0x1c237c3085f),
((.up 48 [46, 44, 112]), 0x1c21842e859),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x580700610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x580700610bc16028020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x580700610bc17028020)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.low 48 [47, 46, 44, 64, 16, 112]), 0x580700610bc1702c020),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x580700610bc1702c050),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x5803085e0b816028020),
((.endpt 47 1), 0xb0905),
((.endpt 47 2), 0xb0907),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 13), 0xb091d),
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
((.endpt 48 18), 0xb1927)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.endpt 48 24), 0xb1933),
((.endpt 48 30), 0xb193f),
((.endpt 48 33), 0xb1945),
((.endpt 48 34), 0xb1947),
((.endpt 48 36), 0xb194b),
((.endpt 48 40), 0xb1953),
((.up 50 [49, 52, 54]), 0xda1a432863),
((.up 50 [49, 52, 58]), 0xea1a432863),
((.up 50 [49, 52, 34]), 0xd219431845),
((.up 50 [49, 52, 18]), 0xd219431825),
((.up 50 [49, 54, 34]), 0xda19431845),
((.up 50 [49, 54, 18]), 0xda19431825),
((.up 50 [49, 58, 34]), 0xea19431845),
((.up 50 [49, 58, 18]), 0xea19431825),
((.up 50 [49, 34, 18]), 0xca18c22825),
((.up 51 [52, 49, 55]), 0xde1a433863),
((.up 51 [52, 49, 59]), 0xee1a433863),
((.up 51 [52, 49, 35]), 0xd219c31847),
((.up 51 [49, 55, 35]), 0xde19c31847),
((.up 51 [49, 55, 19]), 0xde19c31827),
((.up 51 [49, 59, 35]), 0xee19c31847),
((.low 51 [52, 55, 59, 35, 19, 115]), 0x2cc3983b06e0d019c23026),
((.endpt 50 38), 0xb394f),
((.up 52 [51, 60, 36]), 0xf21a433849),
((.up 52 [51, 60, 20]), 0xf21a433829),
((.up 52 [51, 36, 20]), 0xd219c24829),
((.up 52 [50, 60, 36]), 0xf21a432849),
((.up 52 [50, 60, 20]), 0xf21a432829),
((.up 52 [50, 36, 20]), 0xd219424829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [60, 36, 116]), 0x1d21e434849),
((.up 52 [60, 20, 116]), 0x1d21e434829)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.up 52 [36, 20, 116]), 0x1d21a424829),
((.low 52 [51, 50, 56, 60, 20, 116]), 0x5a0740780d219832028),
((.endpt 51 0), 0xb4903),
((.up 53 [54, 49, 61]), 0xf61b435863),
((.up 53 [55, 49, 61]), 0xf61bc35863),
((.up 53 [55, 49, 37]), 0xde1ac3184b),
((.up 53 [49, 61, 37]), 0xf61ac3184b),
((.up 53 [49, 61, 21]), 0xf61ac3182b),
((.up 53 [49, 37, 21]), 0xd618c2582b),
((.low 53 [54, 55, 61, 37, 21, 117]), 0x2d43a83d06e0d81ac2502a),
((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [53, 62, 22]), 0xfa1b43582d),
((.up 54 [50, 62, 38]), 0xfa1b43284d),
((.up 54 [50, 62, 22]), 0xfa1b43282d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.low 54 [53, 56, 50, 38, 22, 118]), 0x5b07606d0d41902602c),
((.low 54 [53, 56, 50, 62, 22, 118]), 0x5b07607c0da1a83202c),
((.endpt 53 48), 0xb6963),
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
((.low 55 [56, 53, 51, 39, 23, 119]), 0x5b87706f0d41982702e),
((.endpt 54 24), 0xb7933),
((.up 57 [58, 59, 49]), 0xee1d439863)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.up 57 [58, 61, 49]), 0xf61d439863),
((.up 57 [58, 49, 41]), 0xea1cc31853),
((.up 57 [58, 49, 25]), 0xea1cc31833),
((.up 57 [59, 61, 49]), 0xf61dc39863),
((.up 57 [61, 49, 41]), 0xf61cc31853),
((.up 57 [61, 49, 25]), 0xf61cc31833),
((.low 57 [58, 59, 61, 41, 25, 121]), 0x2e43c83d0760e81cc29032),
((.cycle [57, 58, 59, 60]), 0xf21dc3a873),
((.up 58 [57, 60, 62]), 0xfa1e43a873),
((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [57, 62, 26]), 0xfa1d439835),
((.up 58 [60, 62, 50]), 0xfa1e43a865),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 62, 122]), 0x1ea1f43c875),
((.up 58 [60, 50, 26]), 0xf21d432835),
((.up 58 [60, 26, 122]), 0x1ea1e43a835),
((.up 58 [62, 50, 26]), 0xfa1d432835),
((.up 58 [62, 26, 122]), 0x1ea1f43a835),
((.low 58 [57, 62, 50, 42, 26, 122]), 0x5d07a07c0ea1c832034),
((.low 58 [57, 60, 50, 42, 26, 122]), 0x5d07a0780ea1c832034),
((.endpt 57 0), 0xba903),
((.endpt 57 12), 0xba91b),
((.endpt 57 18), 0xba927),
((.endpt 57 40), 0xba953),
((.endpt 57 48), 0xba963),
((.up 59 [60, 57, 63]), 0xfe1e43b873),
((.up 59 [60, 57, 43]), 0xf21dc39857),
((.up 59 [60, 57, 27]), 0xf21dc39837),
((.up 59 [60, 63, 51]), 0xfe1e43b867),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 27]), 0xfe1e43b837),
((.up 59 [60, 63, 123]), 0x1ee1fc3c877)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 59 [60, 51, 43]), 0xf21dc33857),
((.up 59 [60, 51, 27]), 0xf21dc33837),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [60, 43, 123]), 0x1ee1e43b857),
((.up 59 [60, 27, 123]), 0x1ee1e43b837),
((.up 59 [57, 63, 27]), 0xfe1dc39837),
((.up 59 [63, 51, 43]), 0xfe1dc33857),
((.up 59 [63, 51, 27]), 0xfe1dc33837),
((.up 59 [63, 43, 27]), 0xfe1dc2b837),
((.up 59 [63, 27, 123]), 0x1ee1fc3b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837),
((.low 59 [57, 63, 51, 43, 27, 123]), 0x2ec3d83f0770e41982b036),
((.cycle [59, 60, 123, 124]), 0x1f23dc3c877),
((.endpt 58 0), 0xbb903),
((.endpt 58 12), 0xbb91b),
((.endpt 58 30), 0xbb93f),
((.endpt 58 48), 0xbb963),
((.endpt 58 57), 0xbb975),
((.up 60 [59, 58, 52]), 0xf21dc3a869),
((.up 60 [59, 58, 44]), 0xf21dc3a859),
((.up 60 [59, 58, 28]), 0xf21dc3a839),
((.up 60 [59, 52, 28]), 0xf21dc34839),
((.up 60 [59, 52, 124]), 0x1f21e43b869),
((.up 60 [59, 28, 124]), 0x1f21e43b839),
((.up 60 [58, 52, 28]), 0xf21d434839),
((.up 60 [58, 52, 124]), 0x1f21e43a869),
((.up 60 [58, 28, 124]), 0x1f21e43a839),
((.up 60 [52, 44, 124]), 0x1f21e434859),
((.up 60 [52, 28, 124]), 0x1f21e434839),
((.up 60 [44, 28, 124]), 0x1f21e42c839),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x5e07c0790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x5e07c0790ec1a02c038)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.low 60 [59, 58, 52, 44, 28, 124]), 0x2f03e03c8760e81a02c038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x5e07c0790ec1d02c038),
((.low 60 [59, 58, 64, 52, 28, 124]), 0x5e07c0790ec1d034038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0x5e07c0790ec1d034058),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x5e03c8760e81a02c038),
((.endpt 59 7), 0xbc911),
((.endpt 59 11), 0xbc919),
((.endpt 59 13), 0xbc91d),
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
((.endpt 59 56), 0xbc973),
((.up 61 [62, 63, 57]), 0xfe1f43d873),
((.up 61 [62, 63, 53]), 0xfe1f43d86b),
((.up 61 [62, 63, 45]), 0xfe1f43d85b),
((.up 61 [62, 63, 29]), 0xfe1f43d83b),
((.up 61 [62, 63, 125]), 0x1f61fc3e87b),
((.up 61 [62, 53, 125]), 0x1f61f43d86b),
((.up 61 [62, 29, 125]), 0x1f61f43d83b),
((.up 61 [63, 53, 45]), 0xfe1ec3585b),
((.up 61 [63, 53, 125]), 0x1f61fc3d86b),
((.up 61 [63, 29, 125]), 0x1f61fc3d83b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.low 61 [63, 57, 53, 45, 29, 125]), 0x2f43e83f07b0e41a82d03a),
((.low 61 [62, 57, 53, 45, 29, 125]), 0x2f43e83e07b0e41a82d03a),
((.endpt 60 12), 0xbd91b),
((.endpt 60 40), 0xbd953),
((.endpt 60 48), 0xbd963),
((.up 62 [61, 58, 54]), 0xfa1ec3a86d),
((.up 62 [61, 58, 46]), 0xfa1ec3a85d),
((.up 62 [61, 58, 30]), 0xfa1ec3a83d),
((.up 62 [61, 54, 30]), 0xfa1ec3683d),
((.up 62 [61, 46, 30]), 0xfa1ec2e83d),
((.up 62 [58, 54, 30]), 0xfa1d43683d),
((.up 62 [58, 46, 30]), 0xfa1d42e83d),
((.up 62 [58, 46, 126]), 0x1fa1f43a85d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x5f07e07d0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x5f07e07d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x5f07e07d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x5f07e07d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x5f07e07d0f41d03605c),
((.endpt 61 11), 0xbe919),
((.endpt 61 13), 0xbe91d),
((.endpt 61 19), 0xbe929),
((.endpt 61 21), 0xbe92d),
((.endpt 61 25), 0xbe935),
((.endpt 61 26), 0xbe937),
((.endpt 61 31), 0xbe941),
((.endpt 61 35), 0xbe949),
((.endpt 61 37), 0xbe94d),
((.endpt 61 38), 0xbe94f),
((.endpt 61 42), 0xbe957),
((.endpt 61 47), 0xbe961),
((.endpt 61 59), 0xbe979),
((.up 63 [61, 59, 55]), 0xfe1ec3b86f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.up 63 [61, 59, 47]), 0xfe1ec3b85f),
((.up 63 [61, 59, 31]), 0xfe1ec3b83f),
((.up 63 [61, 55, 31]), 0xfe1ec3783f),
((.up 63 [61, 47, 31]), 0xfe1ec2f83f),
((.up 63 [59, 55, 31]), 0xfe1dc3783f),
((.up 63 [59, 47, 31]), 0xfe1dc2f83f),
((.up 63 [59, 31, 127]), 0x1fe1fc3b83f),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x5f87f07f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x5f87f07f0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x5f87f07f0f41d82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0x5f87f07f0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x5f87f07f0f41d83705e),
((.endpt 62 11), 0xbf919),
((.endpt 62 13), 0xbf91d),
((.endpt 62 19), 0xbf929),
((.endpt 62 25), 0xbf935),
((.endpt 62 26), 0xbf937),
((.endpt 62 31), 0xbf941),
((.endpt 62 35), 0xbf949),
((.endpt 62 38), 0xbf94f),
((.endpt 62 42), 0xbf957),
((.endpt 62 47), 0xbf961),
((.endpt 62 59), 0xbf979),
((.endpt 62 61), 0xbf97d),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 66 [65, 70, 74]), 0x12a23442883),
((.up 68 [72, 76, 84]), 0x15226448889),
((.up 68 [72, 76, 100]), 0x19226448889),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.low 68 [67, 66, 76, 84, 100, 4]), 0x3205409811221842008),
((.up 70 [72, 78, 86]), 0x15a2744888d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.up 70 [72, 78, 102]), 0x19a2744888d),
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
((.up 74 [76, 78, 106]), 0x1aa2744c895),
((.up 74 [76, 90, 106]), 0x1aa2d44c895),
((.up 74 [76, 106, 10]), 0x1aa2644a815),
((.up 74 [78, 90, 106]), 0x1aa2d44e895),
((.up 74 [90, 106, 10]), 0x1aa2d44a815),
((.low 74 [73, 78, 66, 90, 106, 10]), 0x3505a09c12a24842014),
((.low 74 [73, 76, 78, 66, 90, 10]), 0x2d04e09812a24842014),
((.cycle [74, 76, 106, 108]), 0x1b23544c895)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.cycle [74, 90, 106, 122]), 0x1ea3545a895),
((.up 75 [76, 79, 91]), 0x16e27c4c897),
((.up 75 [76, 79, 107]), 0x1ae27c4c897),
((.up 75 [76, 91, 107]), 0x1ae2dc4c897),
((.up 75 [76, 91, 11]), 0x16e2644b817),
((.up 75 [76, 107, 11]), 0x1ae2644b817),
((.up 75 [79, 91, 107]), 0x1ae2dc4f897),
((.up 75 [91, 107, 11]), 0x1ae2dc4b817),
((.low 75 [73, 79, 67, 91, 107, 11]), 0x3585b09e12e24843016),
((.low 75 [76, 73, 79, 67, 107, 11]), 0x3584f09812e24843016),
((.low 75 [76, 73, 79, 67, 91, 11]), 0x2d84f09812e24843016),
((.cycle [75, 76, 91, 92]), 0x1722dc4c897),
((.cycle [75, 91, 107, 123]), 0x1ee35c5b897),
((.up 76 [75, 74, 68]), 0x13225c4a889),
((.up 76 [75, 74, 92]), 0x1722644b895),
((.up 76 [75, 74, 12]), 0x13225c4a819),
((.up 76 [75, 80, 108]), 0x1b22844c897),
((.up 76 [75, 80, 12]), 0x1422644b819),
((.up 76 [75, 68, 92]), 0x1722644b889),
((.up 76 [75, 68, 108]), 0x1b22644b889),
((.up 76 [75, 68, 12]), 0x13225c44819),
((.up 76 [75, 92, 12]), 0x1722644b819),
((.up 76 [75, 108, 12]), 0x1b22644b819),
((.up 76 [74, 80, 92]), 0x1722844c895),
((.up 76 [74, 80, 12]), 0x1422644a819),
((.up 76 [74, 68, 92]), 0x1722644a889),
((.up 76 [74, 68, 12]), 0x13225444819),
((.up 76 [74, 92, 12]), 0x1722644a819),
((.up 76 [80, 108, 12]), 0x1b22844c819),
((.up 76 [68, 108, 12]), 0x1b226444819),
((.up 76 [92, 108, 12]), 0x1b22e44c819),
((.low 76 [74, 80, 68, 92, 108, 12]), 0x3605c0a013225044018)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.low 76 [75, 80, 68, 92, 108, 12]), 0x3605c0a013225844018),
((.low 76 [75, 74, 68, 92, 108, 12]), 0x3605c09912c25044018),
((.low 76 [75, 74, 80, 92, 108, 12]), 0x3605c0a01322584a018),
((.low 76 [75, 74, 80, 68, 108, 12]), 0x3605009912c25044018),
((.low 76 [75, 74, 80, 68, 92, 12]), 0x2e05009912c25044018),
((.low 76 [75, 74, 80, 68, 92, 108]), 0x3605c0a01322584a088),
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
((.up 78 [77, 70, 110]), 0x1ba2744d88d),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.low 78 [80, 74, 70, 94, 110, 14]), 0x3705e0a013a2504601c),
((.up 79 [80, 77, 75]), 0x14227c4d897),
((.up 79 [77, 75, 71]), 0x13e26c4b88f),
((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 71, 95]), 0x17e27c4d88f),
((.up 79 [77, 71, 111]), 0x1be27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 76, 72]), 0x14227c4c891),
((.up 80 [79, 72, 96]), 0x1822844f891),
((.up 80 [79, 72, 112]), 0x1c22844f891)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.up 80 [78, 76, 72]), 0x1422744c891),
((.up 80 [78, 72, 96]), 0x1822844e891),
((.up 80 [78, 72, 112]), 0x1c22844e891),
((.up 80 [76, 72, 96]), 0x1822844c891),
((.up 80 [76, 72, 112]), 0x1c22844c891),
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
((.low 83 [84, 81, 91, 67, 115, 19]), 0x3985b0a814e28843026),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x398570a814e28843026),
((.up 84 [83, 82, 92]), 0x1722a4538a5),
((.up 84 [83, 82, 68]), 0x15229c52889),
((.up 84 [83, 82, 116]), 0x1d22a4538a5),
((.up 84 [92, 116, 20]), 0x1d22e454829),
((.up 84 [68, 116, 20]), 0x1d22a444829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 92, 68, 116, 20]), 0x3a05c0a914c29044028),
((.low 84 [83, 82, 88, 68, 116, 20]), 0x3a0580a914c29044028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0x3a05c0b015229852028)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 116]), 0x3a05c0b015229852088),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.up 85 [86, 87, 21]), 0x15e2b45582b),
((.up 85 [86, 93, 21]), 0x1762b45582b),
((.up 85 [87, 93, 21]), 0x1762bc5582b),
((.low 85 [87, 81, 93, 69, 117, 21]), 0x3a85d0ae1562884502a),
((.low 85 [86, 81, 93, 69, 117, 21]), 0x3a85d0ac1562884502a),
((.low 85 [86, 87, 81, 93, 69, 117]), 0x3a85d0ae1582ac5108a),
((.up 86 [85, 94, 70]), 0x17a2b45588d),
((.up 86 [85, 94, 118]), 0x1da2f4568ab),
((.up 86 [85, 70, 118]), 0x1da2b45588d),
((.up 86 [85, 118, 22]), 0x1da2b45582d),
((.up 86 [82, 94, 118]), 0x1da2f4568a5),
((.up 86 [82, 70, 118]), 0x1da2b45288d),
((.up 86 [94, 70, 118]), 0x1da2f45688d),
((.up 86 [70, 118, 22]), 0x1da2b44682d),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 70, 118, 22]), 0x3b0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 70, 22]), 0x2f0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 70, 118]), 0x3b05e0b015a2a85208c),
((.up 87 [85, 83, 95]), 0x17e2bc558a7),
((.up 87 [85, 83, 119]), 0x1de2bc558a7),
((.up 87 [85, 95, 119]), 0x1de2fc578ab),
((.up 87 [85, 95, 23]), 0x17e2bc5582f),
((.up 87 [83, 95, 119]), 0x1de2fc578a7),
((.up 87 [83, 71, 119]), 0x1de2bc5388f),
((.up 87 [95, 71, 119]), 0x1de2fc5788f),
((.up 87 [95, 119, 23]), 0x1de2fc5782f),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.low 87 [88, 85, 83, 71, 119, 23]), 0x3b8580af1542984702e),
((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e),
((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.cycle [87, 88, 95, 96]), 0x1822fc588af),
((.up 88 [87, 84, 72]), 0x1622bc54891),
((.up 88 [87, 96, 72]), 0x1822c457891),
((.up 88 [87, 72, 120]), 0x2c457891),
((.up 88 [86, 84, 72]), 0x1622b454891),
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
((.up 90 [92, 82, 122]), 0x1ea2e45a8a5),
((.up 90 [92, 74, 26]), 0x1722d44a835),
((.up 90 [92, 122, 26]), 0x1ea2e45a835)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.up 90 [94, 82, 74]), 0x17a2d452895),
((.up 90 [94, 82, 122]), 0x1ea2f45a8a5),
((.up 90 [94, 122, 26]), 0x1ea2f45a835),
((.up 90 [82, 122, 26]), 0x1ea2d452835),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 94, 82, 74, 122, 26]), 0x3d05e0b51642904a034),
((.low 90 [89, 92, 82, 74, 122, 26]), 0x3d05c0b51642904a034),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x3d05e0b816a2c84a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.cycle [90, 92, 94, 96]), 0x1822f45c8b5),
((.up 91 [92, 95, 123]), 0x1ee2fc5c8b7),
((.up 91 [92, 83, 75]), 0x1722dc53897),
((.up 91 [92, 83, 123]), 0x1ee2e45b8a7),
((.up 91 [92, 83, 27]), 0x1722dc53837),
((.up 91 [92, 75, 27]), 0x1722dc4b837),
((.up 91 [92, 123, 27]), 0x1ee2e45b837),
((.up 91 [89, 95, 83]), 0x17e2dc598a7),
((.up 91 [89, 95, 75]), 0x17e2dc59897),
((.up 91 [89, 95, 123]), 0x1ee2fc5b8b3),
((.up 91 [89, 83, 75]), 0x16e2cc53897),
((.up 91 [89, 83, 123]), 0x1ee2dc598a7),
((.up 91 [89, 75, 123]), 0x1ee2dc59897),
((.up 91 [89, 75, 27]), 0x16e2cc4b837),
((.up 91 [89, 123, 27]), 0x1ee2dc59837),
((.up 91 [95, 83, 75]), 0x17e2dc53897),
((.up 91 [95, 83, 123]), 0x1ee2fc5b8a7),
((.up 91 [95, 83, 27]), 0x17e2dc53837),
((.up 91 [95, 75, 123]), 0x1ee2fc5b897),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 91 [95, 123, 27]), 0x1ee2fc5b837),
((.up 91 [83, 75, 123]), 0x1ee2dc53897)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.up 91 [83, 75, 27]), 0x16e29c4b837),
((.up 91 [83, 123, 27]), 0x1ee2dc53837),
((.up 91 [75, 123, 27]), 0x1ee2dc4b837),
((.low 91 [89, 95, 83, 75, 123, 27]), 0x3d85f0b71642984b036),
((.low 91 [92, 95, 83, 75, 123, 27]), 0x3d85f0b816e2984b036),
((.low 91 [92, 89, 83, 75, 123, 27]), 0x3d85c0b71642984b036),
((.low 91 [92, 89, 95, 75, 123, 27]), 0x3d85f0b816e2c84b036),
((.low 91 [92, 89, 95, 83, 123, 27]), 0x3d85f0b816e2c853036),
((.low 91 [92, 89, 95, 83, 75, 27]), 0x2f85c0b71642984b036),
((.cycle [91, 92, 95, 96]), 0x1822fc5c8b7),
((.up 92 [91, 90, 96]), 0x1822e45b8b5),
((.up 92 [91, 90, 84]), 0x1722dc5a8a9),
((.up 92 [91, 90, 76]), 0x1722dc5a899),
((.up 92 [91, 90, 124]), 0x1f22e45b8b5),
((.up 92 [91, 96, 84]), 0x1822e45b8a9),
((.up 92 [91, 96, 76]), 0x1822e45b899),
((.up 92 [91, 96, 124]), 0x1f23045c8b7),
((.up 92 [91, 96, 28]), 0x1822e45b839),
((.up 92 [91, 84, 76]), 0x1722dc54899),
((.up 92 [91, 84, 124]), 0x1f22e45b8a9),
((.up 92 [91, 84, 28]), 0x1722dc54839),
((.up 92 [91, 76, 124]), 0x1f22e45b899),
((.up 92 [91, 124, 28]), 0x1f22e45b839),
((.up 92 [90, 96, 84]), 0x1822e45a8a9),
((.up 92 [90, 96, 76]), 0x1822e45a899),
((.up 92 [90, 96, 124]), 0x1f23045c8b5),
((.up 92 [90, 84, 76]), 0x1722d454899),
((.up 92 [90, 84, 124]), 0x1f22e45a8a9),
((.up 92 [96, 84, 76]), 0x1822e454899),
((.up 92 [96, 84, 124]), 0x1f23045c8a9),
((.up 92 [96, 76, 124]), 0x1f23045c899),
((.up 92 [84, 76, 124]), 0x1f22e454899)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.low 92 [91, 90, 84, 76, 124, 28]), 0x3e05c8b61682a04c038),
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
((.up 94 [90, 86, 78]), 0x17a2d45689d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 86, 30]), 0x17a2d45683d),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.up 94 [86, 78, 126]), 0x1fa2f45689d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c),
((.low 94 [93, 96, 86, 78, 126, 30]), 0x3f0600bd1742b04e03c),
((.low 94 [93, 96, 90, 78, 126, 30]), 0x3f0600bd1742d04e03c),
((.up 95 [96, 93, 91]), 0x1822fc5d8b7),
((.up 95 [96, 93, 87]), 0x1822fc5d8af),
((.up 95 [96, 93, 127]), 0x1fe3045f8bb),
((.up 95 [96, 93, 31]), 0x1822fc5d83f),
((.up 95 [96, 91, 87]), 0x1822fc5b8af),
((.up 95 [96, 91, 79]), 0x1822fc5b89f),
((.up 95 [96, 91, 127]), 0x1fe3045f8b7),
((.up 95 [96, 91, 31]), 0x1822fc5b83f),
((.up 95 [96, 87, 79]), 0x1822fc5789f),
((.up 95 [96, 87, 127]), 0x1fe3045f8af),
((.up 95 [96, 87, 31]), 0x1822fc5783f),
((.up 95 [96, 79, 127]), 0x1fe3045f89f),
((.up 95 [96, 79, 31]), 0x1822fc4f83f),
((.up 95 [96, 127, 31]), 0x1fe3045f83f),
((.up 95 [93, 91, 87]), 0x17e2ec5b8af),
((.up 95 [93, 91, 127]), 0x1fe2fc5d8b7),
((.up 95 [93, 91, 31]), 0x17e2ec5b83f),
((.up 95 [93, 87, 127]), 0x1fe2fc5d8af),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.up 95 [91, 87, 31]), 0x17e2dc5783f),
((.up 95 [91, 79, 127]), 0x1fe2fc5b89f),
((.up 95 [91, 79, 31]), 0x17e2dc4f83f),
((.up 95 [91, 127, 31]), 0x1fe2fc5b83f),
((.up 95 [87, 79, 127]), 0x1fe2fc5789f),
((.up 95 [87, 127, 31]), 0x1fe2fc5783f),
((.low 95 [93, 91, 87, 79, 127, 31]), 0x3f85f8ba16c2b84f03e),
((.up 96 [95, 94, 80]), 0x1822fc5e8a1),
((.up 96 [95, 94, 128]), 0x2023045f8bd),
((.up 96 [95, 94, 32]), 0x1822fc5e841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.up 96 [95, 80, 128]), 0x2023045f8a1),
((.up 96 [95, 128, 32]), 0x2023045f841),
((.up 96 [94, 80, 128]), 0x2023045e8a1),
((.up 96 [94, 128, 32]), 0x2023045e841),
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
((.up 98 [100, 102, 106]), 0x1aa334648c5),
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
((.up 103 [111, 119, 71]), 0x1de37c6788f),
((.up 103 [111, 119, 39]), 0x1de37c6784f),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.low 103 [104, 101, 99, 111, 119, 71]), 0x3b86f0d019e3286308e),
((.cycle [103, 104, 119, 120]), 0x3bc688cf),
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
((.up 106 [110, 122, 74]), 0x1ea3746a895),
((.low 106 [105, 110, 98, 122, 74, 42]), 0x7a0dc1aa34862094),
((.low 106 [105, 108, 98, 122, 74, 42]), 0x7a0d81aa34862094),
((.low 106 [105, 108, 110, 98, 74, 42]), 0x6e0d81aa34862094),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x7a0dc1b0354690c4),
((.cycle [106, 108, 110, 112]), 0x1c23746c8d5),
((.cycle [106, 108, 122, 124]), 0x1f23d46c8d5),
((.cycle [106, 110, 122, 126]), 0x1fa3d46e8d5),
((.up 107 [108, 111, 123]), 0x1ee37c6c8d7),
((.up 107 [108, 111, 75]), 0x1be3646b897),
((.up 107 [108, 111, 43]), 0x1be3646b857),
((.up 107 [108, 123, 75]), 0x1ee3646b897),
((.up 107 [108, 123, 43]), 0x1ee3646b857),
((.up 107 [108, 75, 43]), 0x1b235c4b857)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.up 107 [111, 123, 75]), 0x1ee37c6b897),
((.up 107 [111, 75, 43]), 0x1be35c4b857),
((.up 107 [123, 75, 43]), 0x1ee35c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.low 107 [108, 105, 111, 99, 123, 75]), 0x3d86f0d81ae34863096),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x1c23646b8d5),
((.up 108 [107, 106, 100]), 0x1b235c6a8c9),
((.up 108 [107, 106, 124]), 0x1f23646b8d5),
((.up 108 [107, 106, 76]), 0x1b235c6a899),
((.up 108 [107, 100, 124]), 0x1f23646b8c9),
((.up 108 [107, 124, 76]), 0x1f23646b899),
((.up 108 [106, 112, 100]), 0x1c23646a8c9),
((.up 108 [106, 112, 124]), 0x1f23846c8d5),
((.up 108 [106, 112, 76]), 0x1c23646a899),
((.up 108 [106, 112, 44]), 0x1c23646a859),
((.up 108 [106, 100, 124]), 0x1f23646a8c9),
((.up 108 [106, 100, 76]), 0x1b235464899),
((.up 108 [106, 124, 76]), 0x1f23646a899),
((.up 108 [106, 124, 44]), 0x1f23646a859),
((.up 108 [106, 76, 44]), 0x1b23544c859),
((.up 108 [112, 100, 76]), 0x1c236464899),
((.up 108 [112, 124, 76]), 0x1f23846c899),
((.low 108 [107, 112, 100, 124, 76, 44]), 0x3e0700d91ac3204c058),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [110, 125, 77]), 0x1f63746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.low 109 [110, 111, 105, 101, 125, 45]), 0x3e86f0dc1b63486505a),
((.up 110 [109, 112, 106]), 0x1c23746d8d5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.up 110 [109, 106, 102]), 0x1ba36c6a8cd),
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
((.up 111 [107, 103, 79]), 0x1be35c6789f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 111 [103, 127, 79]), 0x1fe37c6789f),
((.low 111 [109, 107, 103, 127, 79, 47]), 0x3f86f8da1ac3384f05e),
((.low 111 [112, 107, 103, 127, 79, 47]), 0x3f8700df1ac3384f05e),
((.low 111 [112, 109, 103, 127, 79, 47]), 0x3f8700df1b43384f05e),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x3f8700df1b43584f05e),
((.low 111 [112, 109, 107, 103, 127, 47]), 0x3f8700df1b43586705e),
((.up 112 [111, 110, 104]), 0x1c237c6e8d1),
((.up 112 [111, 110, 128]), 0x2023846f8dd),
((.up 112 [111, 110, 80]), 0x1c237c6e8a1),
((.up 112 [111, 110, 48]), 0x1c237c6e861),
((.up 112 [111, 108, 128]), 0x2023846f8d9),
((.up 112 [111, 108, 80]), 0x1c237c6c8a1),
((.up 112 [111, 108, 48]), 0x1c237c6c861),
((.up 112 [111, 104, 48]), 0x1c237c68861),
((.up 112 [110, 104, 48]), 0x1c237468861),
((.up 112 [110, 128, 80]), 0x2023846e8a1),
((.up 112 [110, 128, 48]), 0x2023846e861),
((.up 112 [110, 80, 48]), 0x1c237450861),
((.up 112 [108, 128, 80]), 0x2023846c8a1),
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
((.up 116 [120, 124, 100]), 0x3e4748c9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows38 : List C6Projection.Row := [((.up 116 [120, 124, 84]), 0x3e4748a9),
((.up 116 [120, 124, 52]), 0x3e474869),
((.up 116 [120, 100, 84]), 0x3a4648a9),
((.up 116 [120, 100, 52]), 0x3a464869),
((.up 116 [120, 84, 52]), 0x3a454869),
((.up 116 [124, 100, 84]), 0x1f23a4648a9),
((.up 116 [124, 84, 52]), 0x1f23a454869),
((.low 116 [115, 114, 124, 100, 84, 52]), 0x3e0748e61c832054068),
((.cycle [116, 120, 124, 128]), 0x4047c8e9),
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
((.up 120 [119, 116, 128]), 0x404778e9),
((.up 120 [119, 116, 104]), 0x3bc748d1),
((.up 120 [119, 128, 104]), 0x404778d1),
((.up 120 [118, 116, 128]), 0x404768e9),
((.up 120 [118, 116, 104]), 0x3b4748d1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows38OK : C6Projection.checkRows cut rows38 = true := by decide +kernel
private def rows39 : List C6Projection.Row := [((.up 120 [118, 128, 104]), 0x404768d1),
((.up 120 [118, 128, 88]), 0x404768b1),
((.up 120 [116, 128, 104]), 0x404748d1),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x1001d83a0680b0),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x1001dc3a0680b0),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x1001dc3b0680b0),
((.low 120 [119, 118, 116, 104, 88, 56]), 0xee1d83a0680b0),
((.low 120 [119, 118, 116, 128, 88, 56]), 0x1001dc3b0740b0),
((.low 120 [119, 118, 116, 128, 104, 56]), 0x1001dc3b0740d0),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x800ee1d83a0680b0),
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
((.up 123 [124, 107, 59]), 0x1f23dc6b877),
((.up 123 [124, 91, 59]), 0x1f23dc5b877),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7),
((.up 123 [127, 107, 59]), 0x1fe3dc6b877),
((.up 123 [127, 91, 59]), 0x1fe3dc5b877),
((.up 123 [107, 91, 59]), 0x1ee35c5b877),
((.low 123 [121, 127, 115, 107, 91, 59]), 0x3f87b8f21cc3585b076),
((.low 123 [124, 121, 115, 107, 91, 59]), 0x3e07b8f21cc3585b076),
((.low 123 [124, 121, 127, 115, 91, 59]), 0x3f87c0f71e43985b076),
((.low 123 [124, 121, 127, 115, 107, 59]), 0x3f87c0f71e43986b076),
((.up 124 [123, 122, 128]), 0x2023e47b8f5),
((.up 124 [123, 122, 116]), 0x1f23dc7a8e9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows39OK : C6Projection.checkRows cut rows39 = true := by decide +kernel
private def rows40 : List C6Projection.Row := [((.up 124 [123, 122, 92]), 0x1f23dc7a8b9),
((.up 124 [123, 122, 60]), 0x1f23dc7a879),
((.up 124 [123, 128, 108]), 0x2023e47b8d9),
((.up 124 [123, 128, 60]), 0x2023e47b879),
((.up 124 [123, 116, 108]), 0x1f23dc748d9),
((.up 124 [123, 116, 92]), 0x1f23dc748b9),
((.up 124 [123, 116, 60]), 0x1f23dc74879),
((.up 124 [123, 108, 60]), 0x1f23dc6c879),
((.up 124 [123, 92, 60]), 0x1f23dc5c879),
((.up 124 [122, 128, 116]), 0x2023e47a8e9),
((.up 124 [122, 128, 92]), 0x2023e47a8b9),
((.up 124 [122, 128, 60]), 0x2023e47a879),
((.up 124 [122, 116, 92]), 0x1f23d4748b9),
((.up 124 [122, 116, 60]), 0x1f23d474879),
((.up 124 [122, 92, 60]), 0x1f23d45c879),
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
((.low 124 [123, 122, 128, 116, 108, 60]), 0x4007c8f61e83a06c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x4007c8f61e83a06c0b8),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [126, 109, 61]), 0x1fa3ec6d87b),
((.up 125 [126, 93, 61]), 0x1fa3ec5d87b),
((.up 125 [127, 109, 61]), 0x1fe3ec6d87b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows40OK : C6Projection.checkRows cut rows40 = true := by decide +kernel
private def rows41 : List C6Projection.Row := [((.up 125 [127, 93, 61]), 0x1fe3ec5d87b),
((.low 125 [127, 121, 117, 109, 93, 61]), 0x3f87d8f21d43685d07a),
((.low 125 [126, 121, 117, 109, 93, 61]), 0x3f07d8f21d43685d07a),
((.low 125 [126, 127, 121, 117, 93, 61]), 0x3f87e0fb1e43a85d07a),
((.low 125 [126, 127, 121, 117, 109, 61]), 0x3f87e0fb1e43a86d07a),
((.up 126 [125, 128, 122]), 0x2023f47d8f5),
((.up 126 [125, 128, 110]), 0x2023f47d8dd),
((.up 126 [125, 122, 118]), 0x1fa3ec7a8ed),
((.up 126 [125, 122, 94]), 0x1fa3ec7a8bd),
((.up 126 [125, 118, 110]), 0x1fa3ec768dd),
((.up 126 [125, 118, 94]), 0x1fa3ec768bd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [128, 122, 94]), 0x2023f47a8bd),
((.up 126 [128, 122, 62]), 0x2023f47a87d),
((.up 126 [128, 118, 110]), 0x2023f4768dd),
((.up 126 [128, 110, 94]), 0x2023f46e8bd),
((.up 126 [128, 110, 62]), 0x2023f46e87d),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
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
((.up 127 [128, 111, 95]), 0x2023fc6f8bf)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows41OK : C6Projection.checkRows cut rows41 = true := by decide +kernel
private def rows42 : List C6Projection.Row := [((.up 127 [128, 111, 63]), 0x2023fc6f87f),
((.up 127 [125, 123, 119]), 0x1fe3ec7b8ef),
((.up 127 [125, 119, 111]), 0x1fe3ec778df),
((.up 127 [125, 119, 95]), 0x1fe3ec778bf),
((.up 127 [123, 119, 111]), 0x1fe3dc778df),
((.up 127 [123, 119, 95]), 0x1fe3dc778bf),
((.up 127 [123, 119, 63]), 0x1fe3dc7787f),
((.up 127 [123, 111, 63]), 0x1fe3dc6f87f),
((.up 127 [123, 95, 63]), 0x1fe3dc5f87f),
((.up 127 [119, 111, 95]), 0x1fe3bc6f8bf),
((.up 127 [119, 111, 63]), 0x1fe3bc6f87f),
((.up 127 [111, 95, 63]), 0x1fe37c5f87f),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.low 127 [128, 125, 123, 119, 111, 63]), 0x4007f8fa1ec3b86f07e),
((.low 127 [128, 125, 123, 119, 111, 95]), 0x4007f8fa1ec3b86f0be),
((.up 128 [127, 126, 120]), 0x4047f8fd),
((.up 128 [127, 126, 96]), 0x2023fc7e8c1),
((.up 128 [127, 124, 120]), 0x4047f8f9),
((.up 128 [127, 124, 112]), 0x2023fc7c8e1),
((.up 128 [127, 124, 96]), 0x2023fc7c8c1),
((.up 128 [127, 120, 112]), 0x4047f8e1),
((.up 128 [127, 120, 96]), 0x4047f8c1),
((.up 128 [127, 112, 96]), 0x2023fc708c1),
((.up 128 [126, 124, 120]), 0x4047e8f9),
((.up 128 [126, 124, 96]), 0x2023f47c8c1),
((.up 128 [126, 120, 112]), 0x4047e8e1),
((.up 128 [126, 120, 96]), 0x4047e8c1),
((.up 128 [126, 112, 96]), 0x2023f4708c1),
((.up 128 [124, 120, 112]), 0x4047c8e1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows42OK : C6Projection.checkRows cut rows42 = true := by decide +kernel
private def rows43 : List C6Projection.Row := [((.up 128 [124, 120, 96]), 0x4047c8c1),
((.up 128 [124, 112, 96]), 0x2023e4708c1),
((.up 128 [120, 112, 96]), 0x404708c1),
((.low 128 [127, 126, 124, 112, 96, 64]), 0x808fe1f83e0700c0),
((.extra 9 [10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c690cc196),
((.extra 17 [9, 10, 11, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c660cb194),
((.extra 18 [9, 10, 11, 17, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a8348660cb194),
((.extra 20 [9, 10, 11, 17, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d41a6348660cb194),
((.extra 24 [9, 10, 11, 17, 18, 19, 20, 21, 22, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1ae3586a8d41a6348660cb194),
((.extra 30 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 35 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 37 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 38 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 51 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 54 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 63 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62]), 0x7f8fe1fa3f07d8fa1f03dc7b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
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
((.dbl 19 1), 0xd48a8),
((.dbl 20 0), 0xd582a),
((.dbl 20 1), 0xd58aa),
((.dbl 21 0), 0xd682c),
((.dbl 21 1), 0xd68ac)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows43OK : C6Projection.checkRows cut rows43 = true := by decide +kernel
private def rows44 : List C6Projection.Row := [((.dbl 22 0), 0xd782e),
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
((.dbl 30 0), 0xdf83e),
((.dbl 30 1), 0xdf8be),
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
((.dbl 45 0), 0xee85c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows44OK : C6Projection.checkRows cut rows44 = true := by decide +kernel
private def rows45 : List C6Projection.Row := [((.dbl 45 1), 0xee8dc),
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
((.dbl 55 0), 0x1f1),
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
((.dbl 62 1), 0xff8fe),
((.dbl 63 0), 0x201),
((.dbl 63 1), 0x100900),
((.nth 10 42 59), 0x7c8d712e1e42b817),
((.nth 11 17 31), 0x608a513210412819),
((.nth 11 17 35), 0x648a513212412819),
((.nth 11 18 31), 0x608a713210413819),
((.nth 11 19 26), 0x5b8a91320dc14819),
((.nth 11 19 31), 0x608a913210414819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows45OK : C6Projection.checkRows cut rows45 = true := by decide +kernel
private def rows46 : List C6Projection.Row := [((.nth 11 19 47), 0x708a913218414819),
((.nth 11 19 59), 0x7c8a91321e414819),
((.nth 11 19 61), 0x7e8a91321f414819),
((.nth 11 21 35), 0x648ad13212416819),
((.nth 11 24 31), 0x608b313210419819),
((.nth 11 24 42), 0x6b8b313215c19819),
((.nth 11 25 35), 0x648b51321241a819),
((.nth 11 26 31), 0x608b71321041b819),
((.nth 11 26 35), 0x648b71321241b819),
((.nth 11 26 42), 0x6b8b713215c1b819),
((.nth 11 26 47), 0x708b71321841b819),
((.nth 11 26 59), 0x7c8b71321e41b819),
((.nth 11 29 31), 0x608bd1321041e819),
((.nth 11 29 59), 0x7c8bd1321e41e819),
((.nth 11 31 35), 0x648c113212420819),
((.nth 11 31 42), 0x6b8c113215c20819),
((.nth 11 31 47), 0x708c113218420819),
((.nth 11 31 51), 0x748c11321a420819),
((.nth 11 31 53), 0x768c11321b420819),
((.nth 11 31 54), 0x778c11321bc20819),
((.nth 11 31 59), 0x7c8c11321e420819),
((.nth 11 31 60), 0x7d8c11321ec20819),
((.nth 11 35 47), 0x708c913218424819),
((.nth 11 35 59), 0x7c8c91321e424819),
((.nth 11 35 61), 0x7e8c91321f424819),
((.nth 11 37 59), 0x7c8cd1321e426819),
((.nth 11 38 59), 0x7c8cf1321e427819),
((.nth 11 42 46), 0x6f8d713217c2b819),
((.nth 11 42 47), 0x708d71321842b819),
((.nth 11 42 51), 0x748d71321a42b819),
((.nth 11 42 59), 0x7c8d71321e42b819),
((.nth 11 42 60), 0x7d8d71321ec2b819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows46OK : C6Projection.checkRows cut rows46 = true := by decide +kernel
private def rows47 : List C6Projection.Row := [((.nth 11 46 59), 0x7c8df1321e42f819),
((.nth 11 47 53), 0x768e11321b430819),
((.nth 11 47 59), 0x7c8e11321e430819),
((.nth 11 47 60), 0x7d8e11321ec30819),
((.nth 11 47 62), 0x7f8e11321fc30819),
((.nth 11 53 59), 0x7c8ed1321e436819),
((.nth 17 31 47), 0x708c114a18420825),
((.nth 17 31 59), 0x7c8c114a1e420825),
((.nth 18 31 59), 0x7c8c114e1e420827),
((.nth 19 31 47), 0x708c115218420829),
((.nth 19 31 59), 0x7c8c11521e420829),
((.nth 19 42 59), 0x7c8d71521e42b829),
((.nth 20 31 60), 0x7d8c11561ec2082b),
((.nth 24 31 59), 0x7c8c11661e420833),
((.nth 25 31 35), 0x648c116a12420835),
((.nth 25 31 42), 0x6b8c116a15c20835),
((.nth 25 31 47), 0x708c116a18420835),
((.nth 25 31 59), 0x7c8c116a1e420835),
((.nth 25 31 60), 0x7d8c116a1ec20835),
((.nth 26 31 42), 0x6b8c116e15c20837),
((.nth 26 31 47), 0x708c116e18420837),
((.nth 26 31 59), 0x7c8c116e1e420837),
((.nth 26 42 47), 0x708d716e1842b837),
((.nth 26 42 59), 0x7c8d716e1e42b837),
((.nth 26 47 59), 0x7c8e116e1e430837),
((.nth 31 35 47), 0x708c918218424841),
((.nth 31 35 59), 0x7c8c91821e424841),
((.nth 31 37 47), 0x708cd18218426841),
((.nth 31 38 47), 0x708cf18218427841),
((.nth 31 42 47), 0x708d71821842b841),
((.nth 31 42 51), 0x748d71821a42b841),
((.nth 31 42 59), 0x7c8d71821e42b841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows47OK : C6Projection.checkRows cut rows47 = true := by decide +kernel
private def rows48 : List C6Projection.Row := [((.nth 31 47 53), 0x768e11821b430841),
((.nth 31 47 54), 0x778e11821bc30841),
((.nth 31 47 58), 0x7b8e11821dc30841),
((.nth 31 47 59), 0x7c8e11821e430841),
((.nth 31 47 60), 0x7d8e11821ec30841),
((.nth 31 47 62), 0x7f8e11821fc30841),
((.nth 31 53 59), 0x7c8ed1821e436841),
((.nth 31 54 59), 0x7c8ef1821e437841),
((.nth 31 58 59), 0x7c8f71821e43b841),
((.nth 35 37 47), 0x708cd19218426849),
((.nth 35 47 59), 0x7c8e11921e430849),
((.nth 35 47 61), 0x7e8e11921f430849),
((.nth 35 47 62), 0x7f8e11921fc30849),
((.nth 38 47 59), 0x7c8e119e1e43084f),
((.nth 42 47 59), 0x7c8e11ae1e430857),
((.nth 42 47 60), 0x7d8e11ae1ec30857),
((.nth 42 59 60), 0x7d8f91ae1ec3c857),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 11 0 32 1), 0x4c018),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x1f02a03c028),
((.pair 21 0 31 0), 0x1802b02002c),
((.pair 21 0 32 1), 0x5602c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows48OK : C6Projection.checkRows cut rows48 = true := by decide +kernel
private def rows49 : List C6Projection.Row := [((.pair 31 0 32 1), 0x60040),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 41 0), 0xd4),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 35 0 59 0), 0x1f03203c048),
((.pair 37 0 41 0), 0x3506604c),
((.pair 37 0 61 0), 0x1f83303e04c),
((.hole 5), 0x8304600c),
((.firstc false 2 5), 0x15f20d),
((.stayc false 3 1), 0x1692bf),
((.stayc false 4 1), 0x1732d3),
((.stayc false 5 1), 0x17d2e7),
((.stayc false 6 1), 0x1872fb),
((.hole 15), 0x88050020),
((.incc false 7 2 15), 0xc9187a21),
((.stayc false 8 2), 0x19c325),
((.stayc false 9 2), 0x1a6339),
((.stayc false 10 2), 0x1b034d),
((.hole 23), 0x8c058030),
((.incc false 11 3 23), 0xdd9b0a31),
((.stayc false 12 3), 0x1c5377),
((.hole 27), 0x8e05c038),
((.incc false 13 4 27), 0xe81c5a39),
((.stayc false 14 4), 0x1da3a1),
((.stayc false 15 4), 0x1e43b5),
((.stayc false 16 4), 0x1ee3c9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows49OK : C6Projection.checkRows cut rows49 = true := by decide +kernel
private def rows50 : List C6Projection.Row := [((.hole 34), 0x91863046),
((.incc false 17 5 34), 0xfc9eea47),
((.hole 36), 0x9286504a),
((.stayc false 18 5), 0x2033f3),
((.incc false 18 6 36), 0x1021f9a4b),
((.hole 39), 0x94068050),
((.incc false 19 6 39), 0x107203a51),
((.incc false 19 7 39), 0x107a04a51),
((.hole 40), 0x94869052),
((.stayc false 20 6), 0x21841d),
((.stayc false 20 7), 0x21941f),
((.incc false 20 7 40), 0x10ca0ea53),
((.hole 43), 0x9606c058),
((.incc false 21 7 43), 0x111a18a59),
((.incc false 21 8 43), 0x112219a59),
((.stayc false 22 7), 0x22d447),
((.stayc false 22 8), 0x22e449),
((.stayc false 23 7), 0x23745b),
((.stayc false 23 8), 0x23845d),
((.stayc false 24 7), 0x24146f),
((.stayc false 24 8), 0x242471),
((.stayc false 25 7), 0x24b483),
((.stayc false 25 8), 0x24c485),
((.hole 53), 0x9b07606c),
((.incc false 26 8 53), 0x12b24ba6d),
((.incc false 26 9 53), 0x12ba4ca6d),
((.stayc false 27 8), 0x2604ad),
((.stayc false 27 9), 0x2614af),
((.stayc false 28 8), 0x26a4c1),
((.stayc false 28 9), 0x26b4c3),
((.stayc false 29 8), 0x2744d5),
((.stayc false 29 9), 0x2754d7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows50OK : C6Projection.checkRows cut rows50 = true := by decide +kernel
private def rows51 : List C6Projection.Row := [((.hole 60), 0x9e87d07a),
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
((.stayc true 7 5), 0x2df5ab)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows51OK : C6Projection.checkRows cut rows51 = true := by decide +kernel
private def rows52 : List C6Projection.Row := [((.incc true 7 5 14), 0x16fad4a1f),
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
((.stayc true 13 4), 0x31a621),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
((.stayc true 14 5), 0x325637),
((.incc true 14 5 28), 0x192b1aa3b),
((.stayc true 14 6), 0x326639),
((.incc true 14 6 28), 0x19331ba3b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows52OK : C6Projection.checkRows cut rows52 = true := by decide +kernel
private def rows53 : List C6Projection.Row := [((.stayc true 14 7), 0x32763b),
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
((.hole 44), 0x9686d05a),
((.incc true 22 6 44), 0x1bb36ba5b),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 6), 0x3806ed),
((.stayc true 23 7), 0x3816ef),
((.hole 49), 0x99072064),
((.stayc true 24 7), 0x38b703),
((.incc true 24 7 49), 0x1c5b80a65)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows53OK : C6Projection.checkRows cut rows53 = true := by decide +kernel
private def rows54 : List C6Projection.Row := [((.incc true 24 8 49), 0x1c6381a65),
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
private theorem rows54OK : C6Projection.checkRows cut rows54 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12)))) ++ (((rows13 ++ (rows14 ++ rows15)) ++ ((rows16 ++ rows17) ++ (rows18 ++ rows19))) ++ ((rows20 ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ rows26))))) ++ ((((rows27 ++ (rows28 ++ rows29)) ++ ((rows30 ++ rows31) ++ (rows32 ++ rows33))) ++ ((rows34 ++ (rows35 ++ rows36)) ++ ((rows37 ++ rows38) ++ (rows39 ++ rows40)))) ++ (((rows41 ++ (rows42 ++ rows43)) ++ ((rows44 ++ rows45) ++ (rows46 ++ rows47))) ++ ((rows48 ++ (rows49 ++ rows50)) ++ ((rows51 ++ rows52) ++ (rows53 ++ rows54))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12)))) ++ (((rows13 ++ (rows14 ++ rows15)) ++ ((rows16 ++ rows17) ++ (rows18 ++ rows19))) ++ ((rows20 ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ rows26))))) ((((rows27 ++ (rows28 ++ rows29)) ++ ((rows30 ++ rows31) ++ (rows32 ++ rows33))) ++ ((rows34 ++ (rows35 ++ rows36)) ++ ((rows37 ++ rows38) ++ (rows39 ++ rows40)))) ++ (((rows41 ++ (rows42 ++ rows43)) ++ ((rows44 ++ rows45) ++ (rows46 ++ rows47))) ++ ((rows48 ++ (rows49 ++ rows50)) ++ ((rows51 ++ rows52) ++ (rows53 ++ rows54))))) (C6Projection.checkJoin cut (((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12)))) (((rows13 ++ (rows14 ++ rows15)) ++ ((rows16 ++ rows17) ++ (rows18 ++ rows19))) ++ ((rows20 ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ rows26)))) (C6Projection.checkJoin cut ((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12))) (C6Projection.checkJoin cut (rows0 ++ (rows1 ++ rows2)) (rows3 ++ (rows4 ++ rows5)) (C6Projection.checkJoin cut rows0 (rows1 ++ rows2) rows0OK (C6Projection.checkJoin cut rows1 rows2 rows1OK rows2OK)) (C6Projection.checkJoin cut rows3 (rows4 ++ rows5) rows3OK (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK))) (C6Projection.checkJoin cut (rows6 ++ (rows7 ++ rows8)) ((rows9 ++ rows10) ++ (rows11 ++ rows12)) (C6Projection.checkJoin cut rows6 (rows7 ++ rows8) rows6OK (C6Projection.checkJoin cut rows7 rows8 rows7OK rows8OK)) (C6Projection.checkJoin cut (rows9 ++ rows10) (rows11 ++ rows12) (C6Projection.checkJoin cut rows9 rows10 rows9OK rows10OK) (C6Projection.checkJoin cut rows11 rows12 rows11OK rows12OK)))) (C6Projection.checkJoin cut ((rows13 ++ (rows14 ++ rows15)) ++ ((rows16 ++ rows17) ++ (rows18 ++ rows19))) ((rows20 ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ rows26))) (C6Projection.checkJoin cut (rows13 ++ (rows14 ++ rows15)) ((rows16 ++ rows17) ++ (rows18 ++ rows19)) (C6Projection.checkJoin cut rows13 (rows14 ++ rows15) rows13OK (C6Projection.checkJoin cut rows14 rows15 rows14OK rows15OK)) (C6Projection.checkJoin cut (rows16 ++ rows17) (rows18 ++ rows19) (C6Projection.checkJoin cut rows16 rows17 rows16OK rows17OK) (C6Projection.checkJoin cut rows18 rows19 rows18OK rows19OK))) (C6Projection.checkJoin cut (rows20 ++ (rows21 ++ rows22)) ((rows23 ++ rows24) ++ (rows25 ++ rows26)) (C6Projection.checkJoin cut rows20 (rows21 ++ rows22) rows20OK (C6Projection.checkJoin cut rows21 rows22 rows21OK rows22OK)) (C6Projection.checkJoin cut (rows23 ++ rows24) (rows25 ++ rows26) (C6Projection.checkJoin cut rows23 rows24 rows23OK rows24OK) (C6Projection.checkJoin cut rows25 rows26 rows25OK rows26OK))))) (C6Projection.checkJoin cut (((rows27 ++ (rows28 ++ rows29)) ++ ((rows30 ++ rows31) ++ (rows32 ++ rows33))) ++ ((rows34 ++ (rows35 ++ rows36)) ++ ((rows37 ++ rows38) ++ (rows39 ++ rows40)))) (((rows41 ++ (rows42 ++ rows43)) ++ ((rows44 ++ rows45) ++ (rows46 ++ rows47))) ++ ((rows48 ++ (rows49 ++ rows50)) ++ ((rows51 ++ rows52) ++ (rows53 ++ rows54)))) (C6Projection.checkJoin cut ((rows27 ++ (rows28 ++ rows29)) ++ ((rows30 ++ rows31) ++ (rows32 ++ rows33))) ((rows34 ++ (rows35 ++ rows36)) ++ ((rows37 ++ rows38) ++ (rows39 ++ rows40))) (C6Projection.checkJoin cut (rows27 ++ (rows28 ++ rows29)) ((rows30 ++ rows31) ++ (rows32 ++ rows33)) (C6Projection.checkJoin cut rows27 (rows28 ++ rows29) rows27OK (C6Projection.checkJoin cut rows28 rows29 rows28OK rows29OK)) (C6Projection.checkJoin cut (rows30 ++ rows31) (rows32 ++ rows33) (C6Projection.checkJoin cut rows30 rows31 rows30OK rows31OK) (C6Projection.checkJoin cut rows32 rows33 rows32OK rows33OK))) (C6Projection.checkJoin cut (rows34 ++ (rows35 ++ rows36)) ((rows37 ++ rows38) ++ (rows39 ++ rows40)) (C6Projection.checkJoin cut rows34 (rows35 ++ rows36) rows34OK (C6Projection.checkJoin cut rows35 rows36 rows35OK rows36OK)) (C6Projection.checkJoin cut (rows37 ++ rows38) (rows39 ++ rows40) (C6Projection.checkJoin cut rows37 rows38 rows37OK rows38OK) (C6Projection.checkJoin cut rows39 rows40 rows39OK rows40OK)))) (C6Projection.checkJoin cut ((rows41 ++ (rows42 ++ rows43)) ++ ((rows44 ++ rows45) ++ (rows46 ++ rows47))) ((rows48 ++ (rows49 ++ rows50)) ++ ((rows51 ++ rows52) ++ (rows53 ++ rows54))) (C6Projection.checkJoin cut (rows41 ++ (rows42 ++ rows43)) ((rows44 ++ rows45) ++ (rows46 ++ rows47)) (C6Projection.checkJoin cut rows41 (rows42 ++ rows43) rows41OK (C6Projection.checkJoin cut rows42 rows43 rows42OK rows43OK)) (C6Projection.checkJoin cut (rows44 ++ rows45) (rows46 ++ rows47) (C6Projection.checkJoin cut rows44 rows45 rows44OK rows45OK) (C6Projection.checkJoin cut rows46 rows47 rows46OK rows47OK))) (C6Projection.checkJoin cut (rows48 ++ (rows49 ++ rows50)) ((rows51 ++ rows52) ++ (rows53 ++ rows54)) (C6Projection.checkJoin cut rows48 (rows49 ++ rows50) rows48OK (C6Projection.checkJoin cut rows49 rows50 rows49OK rows50OK)) (C6Projection.checkJoin cut (rows51 ++ rows52) (rows53 ++ rows54) (C6Projection.checkJoin cut rows51 rows52 rows51OK rows52OK) (C6Projection.checkJoin cut rows53 rows54 rows53OK rows54OK))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1_H3_R1.H2 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h42 h120 h56 h64 h97
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = false := Bool.eq_false_iff.mpr (fun e => h42 ((C6Projection.modelSeenZ z d' w' 42 (by decide)).mp e))
  have m120 : Higher.Six.model (C6Projection.ofZ z) d' w' 120 = true := (C6Projection.modelSeenZ z d' w' 120 (by decide)).mpr h120
  have m56 : Higher.Six.model (C6Projection.ofZ z) d' w' 56 = false := Bool.eq_false_iff.mpr (fun e => h56 ((C6Projection.modelSeenZ z d' w' 56 (by decide)).mp e))
  have m64 : Higher.Six.model (C6Projection.ofZ z) d' w' 64 = false := Bool.eq_false_iff.mpr (fun e => h64 ((C6Projection.modelSeenZ z d' w' 64 (by decide)).mp e))
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  apply Case0.close hs hc sub
  intro k hk
  change (0x2000000000008000000000000000100010000001000000000000000000000 : Nat).testBit k = true at hk
  rw [show (0x2000000000008000000000000000100010000001000000000000000000000 : Nat) = (2^84) ||| ((2^241) ||| ((2^112) ||| ((2^128) ||| ((2^195))))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [m42,m120,m56,m64,m97]
